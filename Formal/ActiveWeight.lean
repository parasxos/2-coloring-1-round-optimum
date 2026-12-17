module

public import ActiveTriangle

@[expose] public section


/-! E06. The integral of the missing triangle over the active strip
is the weighted exterior triangle of the actual high child. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal
open Collapse (Bounded bbits)
variable {f : Rule} {w r : I}

def density (f : Rule) (w z : I) := ∫ b, (traceStrip f w).indicator (1:I × I → ℝ) (b,z)

lemma density_meas (ha : Alternating f) (w : I) : Measurable (density f w) :=
  (measurable_const.indicator (strip_meas ha w) : Measurable
    ((traceStrip f w).indicator (1:I × I → ℝ))).stronglyMeasurable.integral_prod_left'.measurable

lemma density_range (ha : Alternating f) (w z : I) : density f w z ∈ Icc 0 (w:ℝ) := by
  let S := {b | (b,z) ∈ traceStrip f w}
  have hm : MeasurableSet S := (strip_meas ha _).preimage (measurable_id.prodMk measurable_const)
  have he : density f w z = volume.real S := integral_indicator_one hm
  rw [he,← int_len w]
  exact ⟨measureReal_nonneg,measureReal_mono (show S ⊆ Iic w from fun _ h => h.1)⟩

lemma density_integral (ha : Alternating f) (w : I) {g : I → ℝ} (hg : Integrable g volume) :
    (∫ z in Ioc w 1, density f w z*g z) = ∫ p in traceStrip f w, g p.2 := by
  have hs := strip_meas ha w
  have hi : Integrable (fun p : I × I => g p.2) volume := hg.comp_snd volume
  rw [← integral_indicator measurableSet_Ioc,← integral_indicator hs,
    Measure.volume_eq_prod (α:=I) (β:=I),integral_prod_symm _ (hi.indicator hs)]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : w < z
  · rw [indicator_of_mem (show z ∈ Ioc w 1 from ⟨h,z.2.2⟩),density,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with b
    by_cases hz : (b,z) ∈ traceStrip f w <;> simp [indicator,hz]
  rw [indicator_of_notMem (show z ∉ Ioc w 1 from fun he => h he.1)]
  exact (integral_eq_zero_of_ae (Eventually.of_forall fun b =>
    indicator_of_notMem (show (b,z) ∉ traceStrip f w from fun he => h he.2.1) _)).symm

lemma density_mass (ha : Alternating f) (w : I) :
    Child.mass (density f w) w = volume.real (traceStrip f w) := by
  have e := density_integral ha w (integrable_const (1:ℝ))
  simp only [mul_one,setIntegral_const,smul_eq_mul] at e
  exact e

lemma missing_weight (hf : Measurable f) (ha : Alternating f) (w r : I) :
    (∫ p in traceStrip f w, missing f r p.2) =
      Child.highTriangle f (density f w) w r := by
  let W := density f w
  let G (x : T) := W x.1*(1-bits f x)
  have hw : Bounded W := Bounded.unit (density_meas ha w)
    (fun z => ⟨(density_range ha w z).1,(density_range ha w z).2.trans w.2.2⟩)
  have hi : Integrable G volume :=
    ((hw.comp measurable_fst).mul ((Bounded.const 1).sub (bbits hf))).int
  have he (z : I) : density f w z*missing f r z = ∫ p in tri r, G (z,p) := by
    exact (integral_const_mul _ _).symm
  have hW : Integrable (fun p : I × I => ∫ z in Ioc w 1, G (z,p)) volume := by
    let S := (Prod.fst : T → I) ⁻¹' Ioc w 1
    have hm : MeasurableSet S := measurableSet_Ioc.preimage measurable_fst
    have e (p : I × I) : (∫ z in Ioc w 1, G (z,p)) = ∫ z, S.indicator G (z,p) := by
      rw [← integral_indicator measurableSet_Ioc]
      rfl
    simp_rw [e]
    exact (hi.indicator hm).integral_prod_right
  rw [← density_integral ha w (missing_int hf r)]
  simp_rw [he]
  have hi' : Integrable G (((volume : Measure I).restrict (Ioc w 1)).prod
      ((volume : Measure (I × I)).restrict (tri r))) := by
    rw [Measure.prod_restrict]; exact hi.integrableOn
  rw [integral_integral_swap hi',tri_expand hW]
  rfl

end Colouring.Continuum.Intermediate
#print axioms Colouring.Continuum.Intermediate.missing_weight
