module

public import StripWingCost

@[expose] public section


/-! A07. Split the exact action difference over the residual
interval and the middle band. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

variable {A : Pair → ℝ} {S T' : Set I}
lemma rect_first (ha : Bounded A) (S T' : Set I) :
    (∫ v in S ×ˢ T', A v) = ∫ y in S, ∫ z in T', A (y,z) := by
  have hh : Integrable A ((volume.restrict S).prod (volume.restrict T')) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ha.int.integrableOn
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod _ hh]
lemma rect_second (ha : Bounded A) (S T' : Set I) :
    (∫ v in S ×ˢ T', A v) = ∫ y in T', ∫ z in S, A (z,y) := by
  have hh : Integrable A ((volume.restrict S).prod (volume.restrict T')) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ha.int.integrableOn
  rw [Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_symm _ hh]
lemma rect_zone (ha : Bounded A) (g : Rule) (l : I) (S : Set I) (hs : MeasurableSet S) :
    (∫ v in S ×ˢ zone g l, A v) =
      (∫ v in S ×ˢ J g l, A v)+(∫ v in S ×ˢ band g, A v) := by
  rw [zone,prod_union]
  exact setIntegral_union (disjoint_left.mpr fun _ h h' =>
    disjoint_left.mp (jb g l) h.2 h'.2) (by exact MeasurableSet.prod hs (bm g))
    ha.int.integrableOn ha.int.integrableOn

namespace Marker
variable (a : Marker)

lemma raw (hh : Measurable h) (g : Rule) (l : I) :
    a.value h-(a.single g l).value h =
      ((∫ v in J g l ×ˢ J g l, a.rCost h v)+(∫ v in J g l ×ˢ band g, a.cCost g l v))+
      ((∫ v in J g l ×ˢ J g l, a.cCost g l v)+(∫ v in J g l ×ˢ J g l, a.lCost g h l v)+
        (∫ v in J g l ×ˢ band g, a.lCost g h l v))+
      (∫ v in band g ×ˢ J g l, a.lCost g h l v)+(∫ v in band g ×ˢ band g, a.lCost g h l v) := by
  have he : (∫ v in zone g l ×ˢ zone g l, a.lCost g h l v) =
      (∫ v in J g l ×ˢ zone g l, a.lCost g h l v)+(∫ v in band g ×ˢ zone g l, a.lCost g h l v) := by
    rw [show zone g l ×ˢ zone g l = J g l ×ˢ zone g l ∪ band g ×ˢ zone g l from union_prod]
    exact setIntegral_union (disjoint_left.mpr fun _ h h' =>
      disjoint_left.mp (jb g l) h.1 h'.1) ((bm g).prod (zm g l))
      (a.lb hh g l).int.integrableOn (a.lb hh g l).int.integrableOn
  rw [a.diff hh,he,rect_zone (a.cb g l) g l _ (jm g l),rect_zone (a.lb hh g l) g l _ (jm g l),
    rect_zone (a.lb hh g l) g l _ (bm g)]
  ring

lemma band_rest (c : Endpoint f g e X s m) (b : Prefix f g h l p)
    (d : a.Ready g l) :
    (∫ v in band g ×ˢ J g l, a.lCost g h l v) ≤ 0 ∧
    (∫ v in band g ×ˢ band g, a.lCost g h l v) ≤
      -((t g-l)*(∫ ξ in band g, a.w₁ f g ξ)) := by
  have hc := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae d.colC
  constructor
  · apply setIntegral_nonpos_ae ((bm g).prod (jm g l))
    filter_upwards [hc,b.out_cap c] with v hv hD hi
    refine mul_nonpos_of_nonneg_of_nonpos (a.posI _) ?_
    have ht : (l:ℝ) ≤ t g := b.flat.trans c.firstLow_term.leR
    linarith only [hv (Or.inr hi.1),hD ((Layer.less_cut c).trans hi.2.1),ht]
  let W := (Prod.snd ⁻¹' {z:I | t g+vm f < (z:ℝ)}).indicator a.I₀
  have hw : Bounded W := a.Ib.indicator ((measurableSet_lt measurable_const
    measurable_subtype_coe).preimage measurable_snd)
  have he : (∫ v in band g ×ˢ band g, W v) = ∫ ξ in band g, a.w₁ f g ξ := by
    rw [rect_first hw]
    apply setIntegral_congr_fun (bm g)
    intro ξ _
    apply setIntegral_congr_fun (bm g)
    intro z _
    by_cases hz : t g+vm f < (z:ℝ) <;> simp [W,hz]
  rw [← he,← integral_const_mul,← integral_neg]
  refine setIntegral_mono_on_ae (a.lb b.meas g l).int.integrableOn
    (hw.int.const_mul _).neg.integrableOn ((bm g).prod (bm g)) ?_
  filter_upwards [hc,b.paid_price c] with v hv hd hi
  obtain ⟨hl,hr⟩ := hd hi.1 hi.2
  have hx := hv (Or.inr hi.1)
  unfold lCost
  by_cases hh : t g+vm f < (v.2:ℝ)
  · rw [show W v = a.I₀ v from indicator_of_mem (show v ∈ Prod.snd ⁻¹' {z:I | t g+vm f < (z:ℝ)} from hh) _]
    linarith only [mul_le_mul_of_nonneg_right (add_le_add (hr hh) hx) (a.posI v)]
  rw [show W v = 0 from indicator_of_notMem (show v ∉ Prod.snd ⁻¹' {z:I | t g+vm f < (z:ℝ)} from hh) _,mul_zero,neg_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (a.posI v) (by linarith only [hl,hx])

#print axioms raw
#print axioms band_rest
end Marker
end Colouring.Continuum.Strip
