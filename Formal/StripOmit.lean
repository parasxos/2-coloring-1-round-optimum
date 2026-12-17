module

public import StripReady

@[expose] public section


/-! A07. An omitted wing action pays for its contribution to the
cutoff on every central row. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

namespace Marker
variable (a : Marker)

lemma price_zero (c : Endpoint f g e X s m) (b : Prefix f g h l p)
    (y : I) :
    (∫ x in J g l, a.center (x,y)*Z g x) ≤
      (∫ x in J g l, a.center (x,y))*(∫ ξ in band g, a.left (y,ξ))+
      ∫ ξ in band g, a.I₀ (y,ξ)*(t g-l-μ g ξ) := by
  let m := ∫ x in J g l, a.center (x,y)
  have hc : Bounded (fun x => a.center (x,y)) := a.bc.bd.comp (measurable_id.prodMk measurable_const)
  have hL : Bounded (fun ξ => a.left (y,ξ)) := a.bl.bd.comp (measurable_const.prodMk measurable_id)
  have hI : Bounded (fun ξ => a.I₀ (y,ξ)) := a.Ib.comp (measurable_const.prodMk measurable_id)
  have hμ : Bounded (fun ξ => t g-l-μ g ξ) := (Bounded.const _).sub (exc_bd _)
  have hd := cutoff_bd g zero_bd
  have hd' : Bounded (fun r : Pair => a.center (r.1,y)*cutoff g 0 r.1 r.2) :=
    (hc.comp measurable_fst).mul hd
  have hi : Integrable (fun r : Pair => a.center (r.1,y)*cutoff g 0 r.1 r.2)
      ((volume.restrict (J g l)).prod (volume.restrict (band g))) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hd'.int.integrableOn
  have hm : 0 ≤ m := by
    apply setIntegral_nonneg measurableSet_Ioo
    intro x _
    rcases a.bc.bit (x,y) with e|e <;> simp [e]
  change _ ≤ m*(_)+_
  unfold Z C
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (f:=fun x ξ => a.center (x,y)*cutoff g 0 x ξ) hi,
    ← integral_add (hL.int.const_mul m).integrableOn (hI.mul hμ).int.integrableOn]
  refine setIntegral_mono_on hi.integral_prod_right
    ((hL.int.const_mul m).add (hI.mul hμ).int).integrableOn measurableSet_Ioo ?_
  intro ξ hξ
  have ht : Integrable (fun x => cutoff g 0 x ξ) volume :=
    (hd.comp (measurable_id.prodMk measurable_const)).int
  have hw : Integrable (fun x => a.center (x,y)*cutoff g 0 x ξ) volume :=
    (hd'.comp (measurable_id.prodMk measurable_const)).int
  rcases a.bl.bit (y,ξ) with he|he
  · simp only [I₀,he,mul_zero,sub_zero,one_mul,zero_add]
    have h₀ := section_length (w:=0) c b hξ
      ⟨le_rfl,sub_nonneg.mpr (show t g ≤ q g from c.term.sel.orient)⟩
    rw [Pi.zero_apply,add_zero] at h₀
    rw [← h₀]
    refine setIntegral_mono_on hw.integrableOn ht.integrableOn measurableSet_Ioo ?_
    intro x _
    exact mul_le_of_le_one_left (ind_box _ (x,ξ)).1
      (by rcases a.bc.bit (x,y) with e|e <;> simp [e])
  simp only [I₀,he,mul_one,sub_self,zero_mul,add_zero]
  refine setIntegral_mono_on hw.integrableOn hc.int.integrableOn measurableSet_Ioo ?_
  intro x _
  exact mul_le_of_le_one_right (by rcases a.bc.bit (x,y) with e|e <;> simp [e])
    (ind_box _ (x,ξ)).2

#print axioms price_zero
end Marker
end Colouring.Continuum.Strip
