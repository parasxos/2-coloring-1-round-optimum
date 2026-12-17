module

public import TreeMiddle
public import SharpReflect

@[expose] public section


/-!
C13. The upper reflection exchanges subintervals of the actual unit
interval. The covariance estimate is integrated on a product of the
two restricted measures and needs no continuity of either profile.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {s a b x y : I}

theorem reflectAbove_anti (s : I) : Antitone (reflectAbove s) :=
  fun x y h => min_le_min (le_refl (1:ℝ)) (sub_le_sub_left (show (x:ℝ) ≤ y from h) (1+(s:ℝ)))

theorem reflectAbove_ge (s x : I) : s ≤ reflectAbove s x := by
  change (s:ℝ) ≤ min 1 (1+(s:ℝ)-x)
  exact le_min s.2.2 (by linarith [x.2.2])

theorem reflectAbove_twice (hx : s ≤ x) : reflectAbove s (reflectAbove s x) = x := by
  apply Subtype.ext
  rw [reflectAbove_val (reflectAbove_ge _ _),reflectAbove_val hx]
  ring

private def turn (s x : I) := unitInterval.symm (reflectLow (unitInterval.symm s) (unitInterval.symm x))

private theorem turn_pres (s : I) : MeasurePreserving (turn s) volume volume :=
  unitInterval.measurePreserving_symm.comp ((reflectLow_pres _).comp unitInterval.measurePreserving_symm)

private theorem turn_eq (hx : x ∈ Ioo s (1:I)) : turn s x = reflectAbove s x := by
  have hh : unitInterval.symm x ∈ Ioo 0 (unitInterval.symm s) := by
    change 0 < (1:ℝ)-x ∧ 1-(x:ℝ) < 1-(s:ℝ)
    exact ⟨sub_pos.mpr hx.2,sub_lt_sub_left (show (s:ℝ) < x from hx.1) (1:ℝ)⟩
  apply Subtype.ext
  unfold turn
  rw [unitInterval.coe_symm_eq,reflectLow_val hh,reflectAbove_val hx.1.le,
    unitInterval.coe_symm_eq,unitInterval.coe_symm_eq]
  ring

private theorem turn_mem (ha : s ≤ a) (hb : s ≤ b) (x : I) :
    turn s x ∈ Ioo (reflectAbove s b) (reflectAbove s a) ↔ x ∈ Ioo a b := by
  have h1 : (reflectAbove s a:ℝ) = 1+(s:ℝ)-a := reflectAbove_val ha
  have h2 : (reflectAbove s b:ℝ) = 1+(s:ℝ)-b := reflectAbove_val hb
  by_cases hx : x ∈ Ioo s (1:I)
  · rw [turn_eq hx]
    change ((reflectAbove s b:ℝ) < reflectAbove s x ∧
      (reflectAbove s x:ℝ) < reflectAbove s a) ↔ (a:ℝ) < x ∧ (x:ℝ) < b
    rw [h1,h2,reflectAbove_val hx.1.le]
    constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith
  have hf : turn s x = x := by
    have hh : unitInterval.symm x ∉ Ioo 0 (unitInterval.symm s) := by
      intro h
      change 0 < (1:ℝ)-x ∧ 1-(x:ℝ) < 1-(s:ℝ) at h
      apply hx
      change (s:ℝ) < x ∧ (x:ℝ) < 1
      constructor <;> linarith
    simp [turn,reflectLow,hh]
  rw [hf]
  exact iff_of_false
    (fun h => hx ⟨(reflectAbove_ge _ _).trans_lt h.1,h.2.trans_le (reflectAbove s a).2.2⟩)
    (fun h => hx ⟨ha.trans_lt h.1,h.2.trans_le b.2.2⟩)

theorem reflectAbove_integral (ha : s ≤ a) (hb : s ≤ b)
    {F : I → ℝ} (hm : Measurable F) :
    (∫ x in Ioo a b, F (reflectAbove s x)) =
      ∫ x in Ioo (reflectAbove s b) (reflectAbove s a), F x := by
  let G := (Ioo (reflectAbove s b) (reflectAbove s a)).indicator F
  have he : (Ioo a b).indicator (fun x => F (reflectAbove s x)) = G ∘ turn s := by
    funext x
    unfold G
    by_cases h : x ∈ Ioo a b
    · have hx : x ∈ Ioo s (1:I) := ⟨ha.trans_lt h.1,h.2.trans_le b.2.2⟩
      rw [indicator_of_mem h,Function.comp_apply,indicator_of_mem ((turn_mem ha hb x).mpr h),
        turn_eq hx]
    · rw [indicator_of_notMem h,Function.comp_apply,
        indicator_of_notMem (mt (turn_mem ha hb x).mp h)]
  have mp := turn_pres s
  rw [← integral_indicator measurableSet_Ioo,he,← integral_indicator measurableSet_Ioo]
  exact (integral_map mp.aemeasurable (hm.indicator measurableSet_Ioo).aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ x, G x ∂μ) mp.map_eq)

theorem opposite_means {μ : Measure I} [IsFiniteMeasure μ] {F G : I → ℝ}
    (hf : Antitone F) (hg : Monotone G) (hF : Integrable F μ) (hG : Integrable G μ)
    (hp : Integrable (fun x => F x*G x) μ) :
    μ.real univ * (∫ x, F x*G x ∂μ) ≤ (∫ x, F x ∂μ)*(∫ x, G x ∂μ) := by
  have h := integral_mono ((hp.comp_fst μ).add (hp.comp_snd μ))
    ((hF.mul_prod hG).add (hG.mul_prod hF)) (fun p : I × I => by
      simp only [Pi.add_apply]
      rcases le_total p.1 p.2 with he|he
      · linarith only [mul_nonneg (sub_nonneg.mpr (hf he)) (sub_nonneg.mpr (hg he))]
      · linarith only [mul_nonneg (sub_nonneg.mpr (hf he)) (sub_nonneg.mpr (hg he))])
  simp only [Pi.add_apply] at h
  erw [integral_add (hp.comp_fst μ) (hp.comp_snd μ),
    integral_add (hF.mul_prod hG) (hG.mul_prod hF)] at h
  erw [integral_fun_fst (fun x => F x*G x),integral_fun_snd (fun x => F x*G x),
    integral_prod_mul F G,integral_prod_mul G F,smul_eq_mul] at h
  linarith only [h]

theorem opposing_int {f : Rule} (ha : Alternating f) (s : I) :
    Integrable (fun x => tailWidth f x*tailWidth (flipOuter f) (reflectAbove s x)) volume := by
  have hm := (tailWidth_anti (flipOuter_alt ha)).measurable.comp (reflectAbove_meas s)
  refine Integrable.of_bound ((tailWidth_anti ha).measurable.mul hm).aestronglyMeasurable 1 ?_
  filter_upwards with x
  have hx := tailWidth_box f x
  have hy := tailWidth_box (flipOuter f) (reflectAbove s x)
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hx.1 hy.1)]
  exact (mul_le_of_le_one_left hy.1 hx.2).trans hy.2

theorem middle_product_raw {f : Rule} (ha : Alternating f) (ha' : s ≤ a)
    (hb : s ≤ b) (hab : a ≤ b) :
    ((b:ℝ)-a) * (∫ x in Ioo a b, tailWidth f x*tailWidth (flipOuter f) (reflectAbove s x)) ≤
      (∫ x in Ioo a b, tailWidth f x) *
        ∫ x in Ioo (reflectAbove s b) (reflectAbove s a), tailWidth (flipOuter f) x := by
  have hg : Monotone (tailWidth (flipOuter f) ∘ reflectAbove s) :=
    fun _ _ h => tailWidth_anti (flipOuter_alt ha) (reflectAbove_anti s h)
  have ih : Integrable (tailWidth (flipOuter f) ∘ reflectAbove s) volume := by
    refine Integrable.of_bound hg.measurable.aestronglyMeasurable 1 ?_
    filter_upwards with x
    rw [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (tailWidth_box _ _).1]
    exact (tailWidth_box _ _).2
  have he := opposite_means (μ := volume.restrict (Ioo a b)) (tailWidth_anti ha) hg
    (tailWidth_int ha).integrableOn ih.integrableOn (opposing_int ha s).integrableOn
  rw [measureReal_def,Measure.restrict_apply_univ,unitInterval.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at he
  rw [← reflectAbove_integral ha' hb (tailWidth_anti (flipOuter_alt ha)).measurable]
  exact he

#print axioms middle_product_raw
end Colouring.Continuum
