module

public import UnequalSplit

@[expose] public section


/-! E04. The cost outside the active strip needs only H₀ ≤ t.
We never need to assert equality for a particular spectator seed. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal
open Collapse (Bounded n Y bn byOut bbits)
variable {f : Rule} {τ : ℝ} {w t : I}

def H₀ (f : Rule) (t : I) (p : I × I) := ∫ x in Iic t, bits f (x,p)
def cubic (f : Rule) (t w : I) := ∫ p in Iic t ×ˢ Iic w, ∫ z in Iic w, bits f (p.1,p.2,z)
def arm (w : I) := Iic w ×ˢ Ioi w

lemma H_int (hf : Measurable f) (t : I) : Integrable (H₀ f t) volume := by
  let S := (Prod.fst : T → I) ⁻¹' Iic t
  have hm : MeasurableSet S := measurableSet_Iic.preimage measurable_fst
  have he (p : I × I) : H₀ f t p = ∫ x, S.indicator (bits f) (x,p) := by
    rw [H₀,← integral_indicator measurableSet_Iic]
    rfl
  rw [funext he]
  exact ((bbits hf).int.indicator hm).integral_prod_right

lemma H_upper (hf : Measurable f) (t : I) (p : I × I) : H₀ f t p ≤ t := by
  have hi := ((bbits hf).comp (measurable_id.prodMk (measurable_const (a:=p)))).int
  have h := setIntegral_mono (s := Iic t) hi.integrableOn (integrable_const (1:ℝ))
    (fun x => (bits_bounds f (x,p)).2)
  rw [setIntegral_const,smul_eq_mul,mul_one,int_len] at h
  exact h

lemma all_split (hf : Measurable f) (w y : I) :
    allCost f y = (∫ z in Iic w, Y f (y,z)) + highCost f w y := by
  have h := ((byOut hf).comp ((measurable_const (a:=y)).prodMk measurable_id)).int
  have he := integral_add_compl (s:=Iic w) measurableSet_Iic h
  rw [compl_Iic] at he
  exact he.symm

lemma split_cubic (hf : Measurable f) (t w : I) :
    (∫ p in Iic t ×ˢ Iic w, Y f p) = cubic f t w + ∫ p in arm w, H₀ f t p := by
  let R := Iic t ×ˢ Iic w
  have hi : Integrable (fun p : (I × I) × I => bits f (p.1.1,p.1.2,p.2)) volume :=
    PairStep.outward_mp.integrable_comp_of_integrable (bbits hf).int
  have e (Z : Set I) (hZ : MeasurableSet Z) : (∫ p in R, ∫ z in Z, bits f (p.1,p.2,z)) =
      ∫ x in Iic t ×ˢ Iic w ×ˢ Z, bits f x := by
    have mp := PairStep.outward_mp
    have he : PairStep.outward ⁻¹' (Iic t ×ˢ Iic w ×ˢ Z) = R ×ˢ Z := by
      ext p
      change (p.1.1 ≤ t ∧ p.1.2 ≤ w ∧ p.2 ∈ Z) ↔ ((p.1.1 ≤ t ∧ p.1.2 ≤ w) ∧ p.2 ∈ Z)
      exact and_assoc.symm
    have hm : MeasurableSet (Iic t ×ˢ Iic w ×ˢ Z) :=
      measurableSet_Iic.prod (measurableSet_Iic.prod hZ)
    rw [← integral_indicator hm,← mp.integral_comp']
    simp_rw [← indicator_comp_right,he]
    erw [
      integral_indicator ((measurableSet_Iic.prod measurableSet_Iic).prod hZ),
      Measure.volume_eq_prod,setIntegral_prod _ hi.integrableOn]
    rfl
  have u : (∫ x in Iic t ×ˢ Iic w ×ˢ Ioi w, bits f x) = ∫ p in arm w, H₀ f t p := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,
      integral_prod_symm _ (by rw [Measure.prod_restrict]; exact (bbits hf).int.integrableOn)]
    rfl
  have h : (∫ p in R, Y f p) = (∫ x in Iic t ×ˢ Iic w ×ˢ (univ : Set I), bits f x) := by
    rw [← e _ MeasurableSet.univ]
    simp_rw [setIntegral_univ,Collapse.int_out hf]
  rw [h,← u,cubic,e _ measurableSet_Iic]
  let S (Z : Set I) := Iic t ×ˢ Iic w ×ˢ Z
  have hd : Disjoint (S (Iic w)) (S (Ioi w)) :=
    disjoint_left.mpr fun _ hl hr => (show w < _ from hr.2.2).not_ge hl.2.2
  have hm : MeasurableSet (S (Ioi w)) :=
    measurableSet_Iic.prod (measurableSet_Iic.prod measurableSet_Ioi)
  have he : S (Iic w) ∪ S (Ioi w) = S univ := by
    ext p; simp only [S,mem_prod,mem_Iic,mem_Ioi,mem_union,mem_univ]; grind
  rw [← setIntegral_union hd hm (bbits hf).int.integrableOn (bbits hf).int.integrableOn,he]

lemma cost_split (hf : Measurable f) (ht : t ≤ w) :
    (∫ y in Iic t, allCost f y) + (∫ y in Ioc t w, highCost f w y) =
      cubic f t w + ∫ p in arm w, H₀ f t p + Y f p := by
  have e : (∫ y in Iic t, allCost f y) =
      (∫ p in Iic t ×ˢ Iic w, Y f p) + ∫ y in Iic t, highCost f w y := by
    rw [Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ (byOut hf).int.integrableOn]
    have hi : Integrable (fun y => ∫ z in Iic w, Y f (y,z)) volume :=
      (allCost_int hf).sub (highCost_int hf w) |>.congr
        (Filter.Eventually.of_forall fun y => by rw [Pi.sub_apply,all_split hf w,add_sub_cancel_right])
    rw [← integral_add hi.integrableOn (highCost_int hf w).integrableOn]
    exact integral_congr_ae (Filter.Eventually.of_forall (all_split hf w))
  rw [e,add_assoc,split_low (highCost_int hf w) ht,split_cubic hf,
    integral_add (H_int hf t).integrableOn (byOut hf).int.integrableOn,add_assoc]
  have hi : (∫ p in arm w, Y f p) = ∫ y in Iic w, highCost f w y :=
    setIntegral_prod (Y f) (byOut hf).int.integrableOn
  rw [hi]

end Colouring.Continuum.Intermediate
