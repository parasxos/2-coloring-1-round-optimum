module

public import Mathlib

@[expose] public section


/-! A16. Affine lower bounds for the first line of the deletion
inequality, by exact chords of two quartics. -/

noncomputable section
namespace Colouring.Continuum.OneFlat.PrefixBound

def C (x : ℝ) := 3-4*x+2*x^2
def base (w l : ℝ) := w-l/3-C l*w^2

private def remQ (a b r w : ℝ) :=
  2*(w^2+w*(a+b)+a^2+a*b+b^2)-4*(1+r)*(w+a+b)+C (-r)

private lemma chord {a b w r x y : ℝ} (hab : a<b) (hl : a≤w) (hu : w≤b)
    (ha : x+y*a < base a (a-r)) (hb : x+y*b < base b (b-r))
    (hr : 0 ≤ remQ a b r w) :
    x+y*w < base w (w-r) := by
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr hab.le)
  have he : 0 < (b-w)*(base a (a-r)-(x+y*a))+(w-a)*(base b (b-r)-(x+y*b)) := by
    rcases hu.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.le))
        (mul_pos (sub_pos.mpr (hab.trans_eq h.symm)) (sub_pos.mpr hb))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (sub_pos.mpr ha))
        (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb.le))
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le)
    (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))) hr
  unfold base remQ C at *
  linarith only [he,hp]

private lemma interpolate {w r l x : ℝ} (hr : 0 < r) (hl : w-r ≤ l) (hu : l≤w)
    (ha : x < base w (w-r)) (hb : x < base w w) :
    x < base w l := by
  apply lt_of_mul_lt_mul_left _ hr.le
  have he : 0 < (w-l)*(base w (w-r)-x)+(l-(w-r))*(base w w-x) := by
    rcases hu.eq_or_lt with h|h
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ha.le))
        (mul_pos (sub_pos.mpr (by linarith only [h,hr])) (sub_pos.mpr hb))
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr h) (sub_pos.mpr ha))
        (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb.le))
  have hp := mul_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (mul_nonneg hr.le (sq_nonneg w))
  unfold base C at *
  linarith only [he,hp]

theorem small_base {w l : ℝ} (hw : 0.29≤w) (hw' : w≤0.35)
    (hl : w-0.125≤l) (hl' : l≤w) : 0.005 < base w l := by
  have hp : 0.29^2 ≤ w^2 := pow_le_pow_left₀ (by norm_num) hw 2
  have h (r:ℝ) (hr : r = 0.125 ∨ r = 0) : 0.005+0*w < base w (w-r) := by
    apply chord (by norm_num) hw hw'
    all_goals rcases hr with rfl|rfl <;> norm_num [remQ,base,C] <;> linarith only [hw,hw',hp]
  apply interpolate (by norm_num) hl hl'
  · simpa only [zero_mul,add_zero] using h _ (.inl rfl)
  · simpa only [zero_mul,add_zero,sub_zero] using h _ (.inr rfl)

theorem large_base {w l : ℝ} (hw : 0.35≤w) (hw' : w≤0.373)
    (hl : w-0.12≤l) (hl' : l≤w) : 0.49*(0.3612-w) < base w l := by
  have hp : 0.35^2 ≤ w^2 := pow_le_pow_left₀ (by norm_num) hw 2
  have h (r:ℝ) (hr : r = 0.12 ∨ r = 0) : 0.49*0.3612+(-0.49)*w < base w (w-r) := by
    apply chord (by norm_num) hw hw'
    all_goals rcases hr with rfl|rfl <;> norm_num [remQ,base,C] <;> linarith only [hw,hw',hp]
  rw [show 0.49*(0.3612-w)=0.49*0.3612+(-0.49)*w by ring]
  apply interpolate (by norm_num) hl hl'
  · exact h _ (.inl rfl)
  · simpa only [sub_zero] using h _ (.inr rfl)

#print axioms small_base
#print axioms large_base
end Colouring.Continuum.OneFlat.PrefixBound
