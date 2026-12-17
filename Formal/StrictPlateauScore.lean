module

public import StrictPlateauData

@[expose] public section


/-! Z07. The cost of the missing area and inequality (3) of joint-plateaus. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau

variable {f : Rule}

lemma int_unit {F : I → ℝ} (m : Measurable F) (e : ∀ i, F i ∈ Icc (0:ℝ) 1) :
    Integrable F volume := by
  refine Integrable.of_bound m.aestronglyMeasurable 1 (Eventually.of_forall fun i => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (e i).1]
  exact (e i).2

lemma int_mul {F G : I → ℝ} (m : Measurable F) (n : Measurable G)
    (e : ∀ i, F i ∈ Icc (0:ℝ) 1) (h : ∀ i, G i ∈ Icc (0:ℝ) 1) :
    Integrable (fun i => F i*G i) volume :=
  int_unit (m.mul n) (fun i => ⟨mul_nonneg (e i).1 (h i).1,
    (mul_le_of_le_one_left (h i).1 (e i).2).trans (h i).2⟩)

lemma mA (f : Rule) : Measurable (A f) := (inverseTrace_mono _).measurable
lemma mB (f : Rule) : Measurable (B f) :=
  (inverseTrace_mono _).measurable.comp unitInterval.measurable_symm
lemma ma (ha : Alternating f) : Measurable (a f) := tailWidth_meas ha
lemma mb (ha : Alternating f) : Measurable (b f) :=
  (tailWidth_meas (flipOuter_alt ha)).comp unitInterval.measurable_symm
lemma A_box (f : Rule) (i : I) : A f i ∈ Icc (0:ℝ) 1 := inv_bounds f i
lemma B_box (f : Rule) (i : I) : B f i ∈ Icc (0:ℝ) 1 := inv_bounds _ _
lemma a_box (f : Rule) (i : I) : a f i ∈ Icc (0:ℝ) 1 := tailWidth_box _ _
lemma b_box (f : Rule) (i : I) : b f i ∈ Icc (0:ℝ) 1 := tailWidth_box _ _

lemma core_j (h : Selected f) : j f = ∫ i in core f, A f i * B f i := by
  rw [j,bottom_law h.meas h.alt h.min,← integral_indicator (show MeasurableSet (core f)
    from measurableSet_Ioo)]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (lowerCut f),volume.ae_ne (edge f)] with i hi hi'
  change A f i * B f i = _
  by_cases k : i ∈ core f
  · rw [indicator_of_mem k]
  rw [indicator_of_notMem k]
  rcases not_and_or.mp (show ¬(lowerCut f < i ∧ i < edge f) from k) with l|l
  · rw [inverse_zero (lt_of_le_of_ne (le_of_not_gt l) hi),zero_mul]
  · have e : σ i < lowerCut (flipOuter f) := by
      rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
      exact lt_of_le_of_ne (le_of_not_gt l) (Ne.symm hi')
    have z : B f i = 0 := inverse_zero e
    rw [z,mul_zero]

lemma flip_cost (h : Selected f) : mean (flipTies f)-mean f =
    (∫ i, A f i*a f i) + (∫ i, B f i*b f i) := by
  have eq : (∫ i, B f i*b f i) = ∫ i, A (flipOuter f) i*a (flipOuter f) i := by
    erw [← integral_map unitInterval.measurePreserving_symm.aemeasurable
      ((mA (flipOuter f)).mul (ma (flipOuter_alt h.alt))).aestronglyMeasurable,
      unitInterval.measurePreserving_symm.map_eq]
    rfl
  rw [eq]
  exact flip_mean_inverses h.meas h.alt h.min

lemma cost_lb (h : Selected f) :
    (E f+D f)*j f ≤ mean (flipTies f)-mean f := by
  rw [flip_cost h,core_j h,add_mul,mul_comm (E f),mul_comm (D f),add_comm]
  apply add_le_add
  · rw [← integral_mul_const]
    apply le_trans _ (setIntegral_le_integral (s:=core f)
      (int_mul (mA f) (ma h.alt) (A_box f) (a_box f))
      (Eventually.of_forall fun i => mul_nonneg (A_box f i).1 (a_box f i).1))
    apply setIntegral_mono_on _ _ measurableSet_Ioo
    · intro i hi
      have hw := core_bounds h hi
      have e : B f i * D f ≤ a f i :=
        (mul_le_mul_of_nonneg_right hw.2.1 (shape h).1).trans
          ((mul_div_cancel₀ _ (tpos h).ne').trans_le hw.2.2.1)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left e (A_box f i).1
    · exact ((int_mul (mA f) (mB f) (A_box f) (B_box f)).mul_const _).integrableOn
    · exact (int_mul (mA f) (ma h.alt) (A_box f) (a_box f)).integrableOn
  · rw [← integral_mul_const]
    apply le_trans _ (setIntegral_le_integral (s:=core f)
      (int_mul (mB f) (mb h.alt) (B_box f) (b_box f))
      (Eventually.of_forall fun i => mul_nonneg (B_box f i).1 (b_box f i).1))
    apply setIntegral_mono_on _ _ measurableSet_Ioo
    · intro i hi
      have hw := core_bounds h hi
      have e : A f i * E f ≤ b f i :=
        (mul_le_mul_of_nonneg_right hw.1 (shape h).2.2.1).trans
          ((mul_div_cancel₀ _ (qpos h).ne').trans_le hw.2.2.2.2.1)
      rw [mul_comm (A f i),mul_assoc]
      exact mul_le_mul_of_nonneg_left e (B_box f i).1
    · exact ((int_mul (mA f) (mB f) (A_box f) (B_box f)).mul_const _).integrableOn
    · exact (int_mul (mB f) (mb h.alt) (B_box f) (b_box f)).integrableOn

lemma cost_ub (h : Selected f) :
    H f + (mean (flipTies f)-mean f) ≤ j f := by
  have he := (dual_score (flip_meas h.meas)).1.trans (flip_score h.meas h.alt h.min)
  have hc := h.min.2 _ (dual_meas (flip_meas h.meas)).nullMeasurable
    (by simp [tilt,point,he])
  rw [(dual_score (flip_meas h.meas)).2] at hc
  unfold H j
  linarith only [hc]

theorem score_bound (h : Selected f) :
    E f + D f ≤ 1 ∧ Sharp.κ₀/scale f ≤ (2-(E f+D f))*(s f)^2 := by
  have m := cost_lb h
  have n := cost_ub h
  constructor
  · apply le_of_mul_le_mul_right _ (qt h).2.2.2.1
    linarith only [m,n,(qt h).2.2.2.2.2]
  · rw [div_le_iff₀ (spos h),mul_assoc,mul_comm ((s f)^2), (shape h).2.2.2.2.2.2]
    linarith only [m,n,h.identity]

#print axioms score_bound
end Colouring.Continuum.ZPlateau
