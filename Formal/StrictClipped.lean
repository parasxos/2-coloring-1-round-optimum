module

public import StrictCrossing

@[expose] public section


/-!
E06. Clip the two widths at the central length. The integral removed
from each width is the same overflow and the clipped masses control
its product. A crossing above the shorter cut gives a sharper control.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau
variable {f : Rule} {w : I}

def clipped (f : Rule) (i : I) := min (width f i) (u f)

lemma clip_int (hf : Measurable f) (ha : Alternating f) : Integrable (clipped f) volume :=
  (width_int hf ha).inf (integrable_const _)

lemma clip_eq (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    (∫ i in Iio (lowerCut f), clipped f i) = area f-overflow f := by
  have he : clipped f = fun i => width f i - extra f i := by
    funext i
    unfold clipped extra
    rcases le_total (width f i) (u f) with l|l
    · rw [min_eq_left l,max_eq_right (sub_nonpos.mpr l),sub_zero]
    · rw [min_eq_right l,max_eq_left (sub_nonneg.mpr l),sub_sub_cancel]
  rw [he,integral_sub (width_int hf ha).integrableOn (extra_int hf ha).integrableOn,
    extra_eq hf ha h,area]

lemma tail_clip (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) (hu : 0 ≤ u f) :
    tailMass f*u f ≤ area f-overflow f := by
  let L := {i | i < lowerCut f ∧ edge f < upperTrace f i}
  have hm : MeasurableSet L := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono ha).measurable.subtype_val)
  have he : (∫ i in Iio (lowerCut f), L.indicator (fun _ => u f) i) ≤
      ∫ i in Iio (lowerCut f), clipped f i := by
    refine setIntegral_mono_on_ae ((integrable_const _).indicator hm).integrableOn
      (clip_int hf ha).integrableOn measurableSet_Iio ?_
    filter_upwards [width_trace hf ha h,width_range hf ha h] with i hi hi'
    intro l
    unfold clipped
    by_cases hL : i ∈ L
    · rw [indicator_of_mem hL,hi l,u_edge]
      exact le_min (sub_le_sub_right (show (edge f:ℝ) ≤ upperTrace f i from hL.2.le) _) le_rfl
    · rw [indicator_of_notMem hL]
      exact le_min (hi' l).1 hu
  have sub : L ⊆ Iio (lowerCut f) := fun _ h' => h'.1
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right sub,setIntegral_const,smul_eq_mul,
    clip_eq hf ha h] at he
  exact he

lemma tail_both (h : Selected f) :
    tailMass f*u f ≤ area f-overflow f ∧
    tailMass (flipOuter f)*u f ≤ area (flipOuter f)-overflow f := by
  have hu := (upos h).le
  have hm := tail_clip (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min) (hu.trans_eq (u_flip f).symm)
  rw [u_flip,← h.overflow_control.1] at hm
  exact ⟨tail_clip h.meas h.alt h.min hu,hm⟩

theorem clipped_nonneg (h : Selected f) :
    0 ≤ area f-overflow f ∧ 0 ≤ area (flipOuter f)-overflow f :=
  ⟨(mul_nonneg measureReal_nonneg (upos h).le).trans (tail_both h).1,
   (mul_nonneg measureReal_nonneg (upos h).le).trans (tail_both h).2⟩

theorem clipped_overflow (h : Selected f) :
    overflow f * (u f)^2 ≤ (area f-overflow f)*(area (flipOuter f)-overflow f) := by
  apply (mul_le_mul_of_nonneg_right h.overflow_control.2 (sq_nonneg _)).trans
  rw [sq,mul_mul_mul_comm]
  exact mul_le_mul (tail_both h).1 (tail_both h).2
    (mul_nonneg measureReal_nonneg (upos h).le) (clipped_nonneg h).1

lemma clip_upper (h : Selected f) : area f - overflow f ≤ q f*u f := by
  rw [← clip_eq h.meas h.alt h.min,q,← massIio (lowerCut f),← smul_eq_mul,← setIntegral_const]
  exact setIntegral_mono (clip_int h.meas h.alt).integrableOn (integrable_const _)
    (fun _ => min_le_right _ _)

theorem Crossing.overflow_bound (c : Crossing f w) (h : Selected f)
    (hw : lowerCut (flipOuter f) < w) :
    overflow f*u f ≤ (q f-w)*(area (flipOuter f)-overflow f) := by
  have sub : tailMass f ≤ q f-w := by
    rw [← len_Ico c.hi,tailMass]
    refine measureReal_mono ?_
    intro b hb
    refine ⟨le_of_not_gt (fun e => ?_),hb.1⟩
    exact hb.2.not_ge ((c.left hw b e).trans (sub_le_sub_left (show t f ≤ (w:ℝ) from c.lo) 1))
  apply (mul_le_mul_of_nonneg_right h.overflow_control.2 (upos h).le).trans
  rw [mul_assoc]
  exact mul_le_mul sub (tail_both h).2 (mul_nonneg measureReal_nonneg (upos h).le)
    (sub_nonneg.mpr c.hi)

#print axioms clipped_overflow
#print axioms Crossing.overflow_bound
end Colouring.Continuum.Intermediate
