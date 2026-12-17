module

public import StrictPlateauTail
public import ZeroMatch

@[expose] public section


/-! Z07. Add the central bound to both outer bounds, using the common
overflow cap. The resulting estimate holds with any R ≥ q/u. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau

variable {f : Rule}

lemma left_eq (ha : Alternating f) :
    (∫ x in Ioo 0 (lowerCut f), curveProduct f x) = right (flipOuter f) := by
  let L := Ioo (0:I) (lowerCut f)
  let R := Ioo (edge (flipOuter f)) (1:I)
  have he : L.indicator (curveProduct f) = fun x => R.indicator (curveProduct (flipOuter f)) (σ x) := by
    funext x
    have equiv : x ∈ L ↔ σ x ∈ R := by
      have z : σ (0:I) = 1 := by apply Subtype.ext; simp
      change (0 < x ∧ x < lowerCut f) ↔ (σ (lowerCut f) < σ x ∧ σ x < 1)
      rw [← z,unitInterval.symm_lt_symm,unitInterval.symm_lt_symm,and_comm]
    by_cases h : x ∈ L
    · rw [indicator_of_mem h,indicator_of_mem (equiv.mp h),curve,curve]
      unfold A B a b
      rw [unitInterval.symm_symm,mul_comm]
      rfl
    rw [indicator_of_notMem h,indicator_of_notMem (mt equiv.mpr h)]
  have hm := (curve_meas (flipOuter_alt ha)).indicator (show MeasurableSet R from measurableSet_Ioo)
  unfold right
  rw [← integral_indicator measurableSet_Ioo,he,← integral_map unitInterval.measurePreserving_symm.aemeasurable
    hm.aestronglyMeasurable,unitInterval.measurePreserving_symm.map_eq,integral_indicator measurableSet_Ioo]

theorem decomposition (h : Selected f) :
    Sharp.κ₀ = right (flipOuter f) + (∫ i in core f, curveProduct f i) + right f := by
  have he : lowerCut f ≤ edge f := (show q f ≤ (edge f:ℝ) from
    sub_nonneg.mp (((u_edge f).symm.trans_gt (upos h)).le))
  have eq : Sharp.κ₀ = ∫ x in Ioo (0:I) 1, curveProduct f x := by
    rw [Sharp.κ₀,← h.score,two_curves h.meas h.alt h.min,← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:I),volume.ae_ne (1:I)] with x hx hx'
    rw [indicator_of_mem (show x ∈ Ioo (0:I) 1 from
      ⟨lt_of_le_of_ne x.2.1 (Ne.symm hx),lt_of_le_of_ne x.2.2 hx'⟩)]
  rw [eq,split_interval (curve_int h.alt) (show (0:I) ≤ edge f from (edge f).2.1)
    (show edge f ≤ (1:I) from (edge f).2.2),split_interval (curve_int h.alt)
    (show (0:I) ≤ lowerCut f from (lowerCut f).2.1) he,left_eq h.alt]
  rfl

lemma sum_bounds (h : Selected f) :
    Sharp.κ₀ ≤ (1-E f)*(1-D f)*j f + scale f*(1-s f)^2 +
      u f*e f*(q f-e f)+u f*d f*(t f-d f)+(e f+d f)*(q f*t f*(1-s f)^2) := by
  have hu : u (flipOuter f) = u f := by
    change 1-t f-q f = 1-q f-t f
    ring
  have l := tail_bound (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min) (hu.trans_gt (upos h))
  rw [hu,← h.overflow_control.1] at l
  change right (flipOuter f) ≤ u f*e f*(q f-e f)+e f*overflow f at l
  have he : 0 ≤ e f+d f := add_nonneg (tailWidth_box _ _).1 (tailWidth_box _ _).1
  have hoe := mul_le_mul_of_nonneg_left (h.overflow_control.2.trans (tail_product h)) he
  linarith only [l,tail_bound h.meas h.alt h.min (upos h),central_bound h,decomposition h,hoe]

lemma e_eq (h : Selected f) : e f = q f * E f := (mul_div_cancel₀ _ (qpos h).ne').symm
lemma d_eq (h : Selected f) : d f = t f * D f := (mul_div_cancel₀ _ (tpos h).ne').symm

theorem upper (h : Selected f) {R : ℝ} (hR : q f ≤ u f*R) :
    Sharp.κ₀/scale f ≤ (1-E f)*(1-D f)*(s f)^2 + (1-s f)^2*(1+(E f+D f)*R)
      + (q f/t f)*E f*(1-E f) + (t f/q f)*D f*(1-D f) := by
  have ht := tpos h
  have hq := qpos h
  have hu := upos h
  have m : e f+d f ≤ u f*R*(E f+D f) := by
    rw [e_eq h,d_eq h,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hR (shape h).2.2.1)
      (mul_le_mul_of_nonneg_right ((qt h).2.1.trans hR) (shape h).1)
  have w := mul_le_mul_of_nonneg_right m (show 0 ≤ q f*t f*(1-s f)^2 by positivity)
  rw [div_le_iff₀ (spos h)]
  apply (sum_bounds h).trans
  apply (add_le_add (le_refl _) w).trans_eq
  rw [← (shape h).2.2.2.2.2.2,e_eq h,d_eq h]
  unfold scale
  field_simp
  ring

#print axioms upper
end Colouring.Continuum.ZPlateau
