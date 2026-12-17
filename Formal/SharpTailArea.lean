module

public import SharpCornerBound
public import SharpHinges

@[expose] public section


/-! The shorter initial segment of the monotone width costs at most
its fraction of the area of the common interval. This is the area
estimate in the tail improvement of alt-contact §2. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {s m t : I}

def traceWidth (f : Rule) (x : I) := (upperTrace f x:ℝ) - lowerCut f

theorem traceWidth_mono (ha : Alternating f) : Monotone (traceWidth f) :=
  fun _ _ h => sub_le_sub_right (show (upperTrace f _ : ℝ) ≤ _ from upperTrace_mono ha h) _

theorem traceWidth_abs (f : Rule) (x : I) : ‖traceWidth f x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_le,traceWidth]
  exact ⟨by linarith only [(upperTrace f x).2.1,(lowerCut f).2.2],
    by linarith only [(upperTrace f x).2.2,(lowerCut f).2.1]⟩

theorem traceWidth_int (ha : Alternating f) : Integrable (traceWidth f) volume :=
  Integrable.of_bound (traceWidth_mono ha).measurable.aestronglyMeasurable 1
    (Filter.Eventually.of_forall (traceWidth_abs f))

theorem traceWidth_area (ha : Alternating f)
    (hi : ∀ᵐ y : I, y < lowerCut f → width f y = (upperTrace f y:ℝ) - lowerCut f)
    (hl : Removal.Flat f s) (hs : s ≤ t) (ht : t ≤ lowerCut f) :
    (∫ y in Ioo s t, traceWidth f y) = ∫ y in Iio t, width f y := by
  have he : (∫ y in Ioo 0 t, traceWidth f y) = ∫ y in Iio t, width f y := by
    rw [← integral_indicator measurableSet_Ioo,← integral_indicator measurableSet_Iio]
    apply integral_congr_ae
    filter_upwards [hi,volume.ae_ne (0:I)] with y hy hy'
    have hpos : (0:I) < y := lt_of_le_of_ne (show (0:I) ≤ y from y.2.1) hy'.symm
    by_cases h : y < t
    · rw [indicator_of_mem (show y ∈ Ioo 0 t from ⟨hpos,h⟩),
        indicator_of_mem (show y ∈ Iio t from h),hy (h.trans_le ht)]
      rfl
    · rw [indicator_of_notMem (show y ∉ Ioo 0 t from fun e => h e.2),
        indicator_of_notMem (show y ∉ Iio t from h)]
  have he' : (∫ y in Ioo 0 s, traceWidth f y) = 0 := by
    apply integral_eq_zero_of_ae
    rw [Filter.EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hl] with y hy
    intro hy'
    rw [traceWidth,hy hy'.1 hy'.2,sub_self,Pi.zero_apply]
  rwa [split_interval (traceWidth_int ha) (show (0:I) ≤ s from s.2.1) hs,he',zero_add] at he

theorem traceWidth_rest (ha : Alternating f)
    (hi : ∀ᵐ y : I, y < lowerCut f → width f y = (upperTrace f y:ℝ) - lowerCut f)
    (hl : Removal.Flat f s) (hs : s < t) (ht : t ≤ lowerCut f) (hm : s ≤ m) (hm' : m ≤ t) :
    area f - ((m:ℝ)-s)*(∫ y in Iio t, width f y)/((t:ℝ)-s) ≤
      ∫ y in Ioo m (lowerCut f), traceWidth f y := by
  rw [area,← traceWidth_area ha hi hl hs.le ht,
    ← traceWidth_area ha hi hl (hs.le.trans ht) le_rfl]
  have hw := traceWidth_int ha
  have hp := traceWidth_mono ha
  have h₁ := setIntegral_mono_on hw.integrableOn (integrable_const (traceWidth f m))
    (measurableSet_Ioo (a := s) (b := m)) (fun _ hx => hp hx.2.le)
  have h₂ := setIntegral_mono_on (integrable_const (traceWidth f m)) hw.integrableOn
    (measurableSet_Ioo (a := m) (b := t)) (fun _ hx => hp hx.1.le)
  rw [setIntegral_const,massIoo hm,smul_eq_mul] at h₁
  rw [setIntegral_const,massIoo hm',smul_eq_mul] at h₂
  rw [split_interval hw hm hm',split_interval hw hm (hm'.trans ht),add_sub_right_comm,
    add_le_iff_nonpos_left,sub_nonpos,le_div_iff₀ (sub_pos.mpr (show (s:ℝ) < t from hs))]
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr (show (m:ℝ) ≤ t from hm')),
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr (show (s:ℝ) ≤ m from hm))]

theorem traceWidth_le (ha : Alternating f) {K : ℝ}
    (hi : ∀ᵐ y : I, y < lowerCut f → width f y = (upperTrace f y:ℝ) - lowerCut f)
    (hu : ∀ᵐ y : I, y < lowerCut f → width f y ≤ K)
    {x : I} (hx : x < lowerCut f) : traceWidth f x ≤ K := by
  have hn : volume (Ioo x (lowerCut f)) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
  obtain ⟨y,hy,h₁,h₂⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae (hi.and hu))
  exact (traceWidth_mono ha hy.1.le).trans ((h₁ hy.2).symm.trans_le (h₂ hy.2))

#print axioms traceWidth_rest
end Colouring.Continuum
