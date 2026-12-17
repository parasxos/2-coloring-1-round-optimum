module

public import Sharp

@[expose] public section


/-! C02. Chord at the limiting shell. A slightly weaker linear
coefficient than the exact chord suffices for the three strict signs. -/
open MeasureTheory
namespace Colouring.Sharp
noncomputable section

private def limitSlope (τ u : ℝ) := if u < τ then τ-(1-τ)*u else 0

private theorem limitSlope_bound {u τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) (hu : 0 ≤ u) :
    0 ≤ limitSlope τ u ∧ limitSlope τ u ≤ τ := by
  unfold limitSlope
  split <;> constructor <;> nlinarith

private theorem limit_point {u v a c τ : ℝ} (ht : 0 < τ) (ht' : τ < 1) (hu : 0 ≤ u)
    (huc : u ≤ c) (hc : c ≤ 1) (ha : 0 ≤ a) (hav : a ≤ v) :
    τ*a-a*c ≤ v*limitSlope τ u*(1-c) := by
  have hv := ha.trans hav
  rcases le_or_gt τ c with h|h
  · have hh := (limitSlope_bound ht ht' hu).1
    exact le_trans (by nlinarith : τ*a-a*c ≤ 0)
      (mul_nonneg (mul_nonneg hv hh) (sub_nonneg.mpr hc))
  unfold limitSlope
  rw [ite_eq_left (huc.trans_lt h),mul_assoc]
  calc
    _ ≤ v*(τ-c) := by nlinarith
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hv
      have hh := mul_nonneg (sub_nonneg.mpr ht'.le)
        (show 0 ≤ c-u+u*c by nlinarith [mul_nonneg hu (hu.trans huc)])
      linarith only [hh]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem limit_row {u v τ : ℝ} {a c : X → ℝ}
    (ht : 0 < τ) (ht' : τ < 1) (hu : 0 ≤ u) (hv : v ≤ 1)
    (ha : Integrable a μ) (hc : Integrable c μ)
    (ha' : ∀ x, a x ∈ Set.Icc 0 v) (hc' : ∀ x, c x ∈ Set.Icc u 1) :
    τ*(∫ x, a x ∂μ) - (∫ x, a x * c x ∂μ) ≤
      v*limitSlope τ u*(1 - ∫ x, c x ∂μ) := by
  have hac : Integrable (fun x => a x * c x) μ :=
    Integrable.of_bound (ha.aestronglyMeasurable.mul hc.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun x => by
        have hx := hu.trans (hc' x).1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha' x).1 hx)]
        exact (mul_le_of_le_one_left hx ((ha' x).2.trans hv)).trans (hc' x).2)
  have he := integral_mono ((ha.const_mul τ).sub hac)
    (((integrable_const 1).sub hc).const_mul (v*limitSlope τ u))
    (fun x => limit_point ht ht' hu (hc' x).1 (hc' x).2 (ha' x).1 (ha' x).2)
  simp only [Pi.sub_apply, integral_sub (ha.const_mul τ) hac, integral_const_mul,
    integral_sub (integrable_const 1) hc, integral_const, probReal_univ, one_smul] at he
  exact he

private theorem limit_signs {u v τ : ℝ}
    (ht : 0 < τ) (ht' : τ < 1) (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u < 1) (hv' : v < 1)
    (h : τ ≤ v*limitSlope τ u + u*limitSlope τ v) :
    u < τ ∧ v < τ ∧ 1 < u+v := by
  have h1 := mul_le_mul_of_nonneg_left (limitSlope_bound ht ht' hu).2 hv
  have h2 := mul_le_mul_of_nonneg_left (limitSlope_bound ht ht' hv).2 hu
  have h3 : u < τ := by
    by_contra! hh
    rw [show limitSlope τ u = 0 by simp [limitSlope,not_lt.mpr hh]] at h
    nlinarith
  have h4 : v < τ := by
    by_contra! hh
    rw [show limitSlope τ v = 0 by simp [limitSlope,not_lt.mpr hh]] at h
    nlinarith
  refine ⟨h3,h4,?_⟩
  have hu0 : 0 < u := by nlinarith
  have hv0 : 0 < v := by nlinarith
  unfold limitSlope at h
  rw [ite_eq_left h3,ite_eq_left h4] at h
  apply lt_of_mul_lt_mul_left _ ht.le
  linarith only [h,mul_pos (sub_pos.mpr ht') (mul_pos hu0 hv0)]

/-- Missing central area and nonnegative shell excess put both full
fractions strictly below the price, with sum strictly above unity. -/
theorem limiting_chord {A B C : X → X → ℝ} {U V : X → ℝ} {τ : ℝ}
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hC : Measurable (Function.uncurry C)) (hU : Measurable U) (hV : Measurable V)
    (hA' : ∀ x y, A x y ∈ Set.Icc (0:ℝ) 1) (hB' : ∀ x y, B x y ∈ Set.Icc (0:ℝ) 1)
    (hC' : ∀ x y, C x y ∈ Set.Icc (0:ℝ) 1) (hU' : ∀ x, U x ∈ Set.Icc (0:ℝ) 1)
    (hV' : ∀ x, V x ∈ Set.Icc (0:ℝ) 1)
    (hAV : ∀ x y, A x y ≤ V y) (hCU : ∀ x y, C x y ≤ U y)
    (hUB : ∀ x y, U y ≤ B y x) (hVB : ∀ x y, V y ≤ B x y)
    (ht : 0 < τ) (ht' : τ < 1)
    (hBlt : (∫ x, ∫ y, B x y ∂μ ∂μ) < 1)
    (hcost : ((∫ x, (∫ y, A x y ∂μ)*(∫ z, B z x ∂μ) ∂μ) +
        ∫ x, (∫ y, C x y ∂μ)*(∫ z, B x z ∂μ) ∂μ) ≤
      τ*((∫ x, ∫ y, A x y ∂μ ∂μ)+(∫ x, ∫ y, C x y ∂μ ∂μ)+(∫ x, ∫ y, B x y ∂μ ∂μ)-1)) :
    (∫ x, U x ∂μ) < τ ∧ (∫ x, V x ∂μ) < τ ∧ 1 < (∫ x, U x ∂μ)+(∫ x, V x ∂μ) := by
  have hD : Measurable (Function.uncurry (fun x y => B y x)) := hB.comp measurable_swap
  have ha := (pair_integrable (μ := μ) hA hA').integral_prod_left
  have hc := (pair_integrable (μ := μ) hC hC').integral_prod_left
  have hb := pair_integrable (μ := μ) hB hB'
  have hd := (pair_integrable (μ := μ) hD (fun x y => hB' y x)).integral_prod_left
  have hu : 0 ≤ ∫ x, U x ∂μ := integral_nonneg (fun x => (hU' x).1)
  have hv : 0 ≤ ∫ x, V x ∂μ := integral_nonneg (fun x => (hV' x).1)
  have h1 := row_box (μ := μ) hA hV hA' hV' hAV
  have h2 := row_box (μ := μ) hC hU hC' hU' hCU
  have h3 := col_box (μ := μ) hD hU (fun x y => hB' y x) hU' hUB
  have h4 := col_box (μ := μ) hB hV hB' hV' hVB
  have hu' := (mean_box hd h3).1.trans_lt ((integral_integral_swap hb).symm.trans_lt hBlt)
  have hv' := (mean_box hb.integral_prod_left h4).1.trans_lt hBlt
  have h5 := limit_row ht ht' hu hv'.le ha hd h1 h3
  have h6 := limit_row ht ht' hv hu'.le hc hb.integral_prod_left h2 h4
  apply limit_signs ht ht' hu hv hu' hv'
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hBlt)
  simp only [Function.uncurry] at h5 h6
  rw [← integral_integral_swap hb] at h5
  linarith only [h5,h6,hcost]

end
end Colouring.Sharp
