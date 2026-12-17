module

public import StrictBudget
public import StrictPlateauSum
public import SharpProjectionCut

@[expose] public section


/-!
P01. The positive residual in the outer interval is increasing. Its
integral over the part before the terminal plateau is bounded by the
length fraction times its integral over the full interval.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau
open Intermediate
variable {f : Rule}

def residual (f : Rule) (x : I) := max (b f x-q f) 0

lemma residual_mono (ha : Alternating f) : Monotone (residual f) :=
  fun _ _ h => max_le_max (sub_le_sub_right
    (tailWidth_anti (flipOuter_alt ha) (unitInterval.symm_le_symm.mpr h)) _) le_rfl

lemma residual_int (ha : Alternating f) : Integrable (residual f) volume :=
  ((int_unit (mb ha) (b_box f)).sub (integrable_const _)).sup (integrable_const _)

lemma residual_mass (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f) :
    (∫ x in Ioo (edge f) 1, residual f x) = t f*u f-T₀ f := by
  let c := lowerCut (flipOuter f)
  have he : (∫ x in Ioo (edge f) 1, residual f x) =
      ∫ y in Iio c, u f - clipped (flipOuter f) y := by
    have mp := unitInterval.measurePreserving_symm
    rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Iio,
      ← mp.map_eq,integral_map mp.aemeasurable
        ((residual_mono ha).measurable.indicator measurableSet_Ioo).aestronglyMeasurable,mp.map_eq]
    have h₀ := width_trace (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf hm)
    apply integral_congr_ae
    filter_upwards [h₀,volume.ae_ne (0:I)] with y hy hn
    by_cases h : y < c
    · have h₁ : σ y ∈ Ioo (edge f) 1 :=
        ⟨unitInterval.symm_lt_symm.mpr h,
          show (1:ℝ)-(y:ℝ) < 1 from sub_lt_self _ (lt_of_le_of_ne y.2.1
            (fun he => hn (Subtype.ext he.symm)))⟩
      rw [indicator_of_mem h₁,indicator_of_mem (show y ∈ Iio c from h),clipped,
        u_flip,hy h,residual,b,unitInterval.symm_symm,tailWidth,u,t,
        show ∀ x y : ℝ, x-min y x = max (x-y) 0 from by
          intro x y
          rcases le_total x y with h|h
          · rw [min_eq_right h,max_eq_right (sub_nonpos.mpr h),sub_self]
          · rw [min_eq_left h,max_eq_left (sub_nonneg.mpr h)]]
      congr 1
      ring
    have h₂ : σ y ∉ Ioo (edge f) 1 :=
      fun hy => h (unitInterval.symm_lt_symm.mp hy.1)
    rw [indicator_of_notMem h₂,indicator_of_notMem (show y ∉ Iio c from h)]
  have he' : overflow f = overflow (flipOuter f) := le_antisymm (BasePair.side hf ha hm)
    (BasePair.side (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf hm))
  rw [he,integral_sub (integrable_const _)
    (clip_int (flipOuter_meas hf) (flipOuter_alt ha)).integrableOn,setIntegral_const,smul_eq_mul,
    massIio,clip_eq (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf hm),T₀,he']
  rfl

lemma tail_factor (f : Rule) {x : I} (hx : x ∈ Ioo (edge f) 1) :
    curveProduct f x = a f x*(b f x-A f x) := by
  have he : σ x < lowerCut (flipOuter f) := by
    rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hx.1
  have z : B f x = 0 := inverse_zero he
  rw [curve,z]
  ring

lemma tail_short (ha : Alternating f) {x : I} (hx : x ∈ Ioo (edge f) 1)
    (hl : upperCut f < (x:ℝ)) : curveProduct f x = 0 := by
  rw [tail_factor f hx,a,tailWidth,upper_after_cut ha hl,show ((1:I):ℝ)=1 from rfl,sub_self,zero_mul]

lemma residual_product (ha : Alternating f) {x : I} (hx : x ∈ Ioo (edge f) 1) :
    curveProduct f x ≤ d f*(residual f x+exc f x) := by
  rw [tail_factor f hx]
  have h : b f x-A f x ≤ residual f x+exc f x := by
    unfold residual
    linarith only [lower_exc f x,le_max_left (b f x-q f) 0]
  exact (mul_le_mul_of_nonneg_left h (a_box f x).1).trans
    (mul_le_mul_of_nonneg_right (tailWidth_anti ha hx.1.le)
      (add_nonneg (le_max_right _ _) measureReal_nonneg))

private lemma average_before (hf : Measurable f) (ha : Alternating f)
    (hm : Minimal 0 f) (ht : 0 < t f) {l : I} (hl : edge f ≤ l) :
    (∫ x in Ioo (edge f) 1, (Iio l).indicator (residual f) x) ≤
      (u f-T₀ f/t f)*(t f-(1-(l:ℝ))) := by
  let R := Ioo (edge f) (1:I)
  let v := (Iio l).indicator (1 : I → ℝ)
  have hv : Antitone v := by
    intro x y he
    by_cases hy : y ∈ Iio l
    · have hx : x ∈ Iio l := lt_of_le_of_lt he hy
      rw [show v x = 1 from indicator_of_mem hx _,show v y = 1 from indicator_of_mem hy _]
    rw [show v y = 0 from indicator_of_notMem hy _]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  have e : (fun x => v x * residual f x) = (Iio l).indicator (residual f) := by
    funext x
    by_cases hx : x ∈ Iio l
    · rw [show v x = 1 from indicator_of_mem hx _,one_mul,indicator_of_mem hx]
    rw [show v x = 0 from indicator_of_notMem hx _,zero_mul,indicator_of_notMem hx]
  have hi : Integrable v volume := (integrable_const _).indicator measurableSet_Iio
  have hp := opposite_means (μ:=volume.restrict R) hv (residual_mono ha)
    hi.integrableOn (residual_int ha).integrableOn
    (by rw [e]; exact ((residual_int ha).indicator measurableSet_Iio).integrableOn)
  have eq : R ∩ Iio l = Ioo (edge f) l := by
    ext x; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans_le l.2.2⟩,h.2⟩⟩
  have mv : (∫ x in R, v x) = t f-(1-(l:ℝ)) := by
    unfold v
    rw [setIntegral_indicator measurableSet_Iio,eq]
    simp only [Pi.one_apply]
    rw [setIntegral_const,smul_eq_mul,mul_one,massIoo hl]
    change (l:ℝ)-(1-t f) = _
    ring
  have mr : volume.real R = t f := by
    rw [massIoo (edge f).2.2]
    change (1:ℝ)-(1-t f) = _
    ring
  rw [measureReal_def,Measure.restrict_apply_univ,← measureReal_def,mr,e,mv,
    residual_mass hf ha hm] at hp
  apply le_of_mul_le_mul_left _ ht
  apply hp.trans_eq
  field_simp

theorem reverse_right (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f)
    (ht : 0<t f) (_hu : 0<u f) (h : 1-upperCut f < t f) :
    right f ≤ d f*((u f-T₀ f/t f)*(t f-(1-upperCut f))+overflow f) := by
  let l : I := ⟨upperCut f,upperCut_box f⟩
  have hl : edge f ≤ l := (show 1-t f ≤ upperCut f by linarith only [h])
  let R := Ioo (edge f) (1:I)
  let g := (Iio l).indicator (residual f)
  have ig := (residual_int ha).indicator (show MeasurableSet (Iio l) from measurableSet_Iio)
  have he := exc_int f
  have hd : 0 ≤ d f := (tailWidth_box _ _).1
  have e : right f ≤ ∫ x in R, d f*(g x+exc f x) := by
    refine setIntegral_mono_on_ae (curve_int ha).integrableOn
      ((ig.add he).const_mul _).integrableOn measurableSet_Ioo ?_
    filter_upwards [volume.ae_ne l] with x hx
    intro hp
    rcases hx.lt_or_gt with he|he
    · rw [show g x = residual f x from indicator_of_mem (show x ∈ Iio l from he) _]
      exact residual_product ha hp
    rw [tail_short ha hp he,show g x = 0 from indicator_of_notMem (show x ∉ Iio l from he.not_gt) _,
      zero_add]
    exact mul_nonneg hd measureReal_nonneg
  rw [integral_const_mul,integral_add ig.integrableOn he.integrableOn,exc_eq ha] at e
  exact e.trans (mul_le_mul_of_nonneg_left (add_le_add (average_before hf ha hm ht hl) le_rfl) hd)

#print axioms reverse_right
end Colouring.Continuum.ZPlateau
