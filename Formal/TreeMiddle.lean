module

public import TreeUpper

@[expose] public section


/-!
C13. The upper endpoint value is a convenient separating value between
the middle interval and its right tail. Neither interval needs that
value to coincide with an essential one-sided limit.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def middleMean (s : I) (f : Rule) :=
  (∫ x in Ioo (lowerCut f) (reflectAbove s (lowerCut (flipOuter f))), tailWidth f x) /
    (1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) + (s:ℝ))

def middleMin (s : I) (f : Rule) :=
  min ((lowerCut (flipOuter f):ℝ) - (s:ℝ))
    (tailWidth f (reflectAbove s (lowerCut (flipOuter f))))

lemma tailWidth_anti {f : Rule} (ha : Alternating f) : Antitone (tailWidth f) :=
  fun _ _ h => sub_le_sub_left (show (upperTrace f _ : ℝ) ≤ _ from upperTrace_mono ha h) 1

lemma tailWidth_box (f : Rule) (x : I) : tailWidth f x ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (upperTrace f x).2.2,sub_le_self _ (upperTrace f x).2.1⟩

lemma tailWidth_meas {f : Rule} (ha : Alternating f) : Measurable (tailWidth f) :=
  (tailWidth_anti ha).measurable

lemma tailWidth_int {f : Rule} (ha : Alternating f) : Integrable (tailWidth f) volume := by
  refine Integrable.of_bound (tailWidth_meas ha).aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (tailWidth_box _ _).1]
  exact (tailWidth_box _ _).2

lemma massIoo {x y : I} (h : x ≤ y) : volume.real (Ioo x y) = (y:ℝ)-x := by
  rw [measureReal_def,unitInterval.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

end Colouring.Continuum
