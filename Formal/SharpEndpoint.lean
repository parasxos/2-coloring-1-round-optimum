module

public import Mathlib

@[expose] public section


/-!
S06 in verification/review-v1/REPAIRS.md (4328fb3).
At d=1/9 the C04 balance forces a unique candidate for the two cuts.
Mixed-decision inversion and the high-child estimate are separate inputs.
-/
namespace Colouring.Sharp

/-- Bottom balance and the two separate bounds on J from C04. -/
def BottomBalance (d q t A B J : ℝ) : Prop :=
  d < q ∧ d < t ∧ 0 ≤ A ∧ 0 ≤ B ∧
  J ≤ (t-d)*A ∧ J ≤ (q-d)*B ∧
  q*t*(1-q-t+d)-d*(q*(1-q)+t*(1-t)) = (t-d)*A+(q-d)*B-J

theorem endpoint_cuts {q t A B J : ℝ} (hb : BottomBalance (1/9) q t A B J) :
    q = 1/3 ∧ t = 1/3 ∧ A = 0 ∧ B = 0 ∧ J = 0 := by
  obtain ⟨hq,ht,ha,hb,hja,hjb,he⟩ := hb
  let m := (t-1/9)*A+(q-1/9)*B-J
  have hm : 0 ≤ m := by
    unfold m
    linarith [mul_nonneg (sub_pos.mpr ht).le ha]
  have hid : m = (q-1/9)*(t-1/9)*(1-q-t-1/9) - (1/9)^2*(1-1/9) := by
    unfold m
    linarith only [he]
  have hu : 0 < 1-q-t-1/9 := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos
      (mul_pos (sub_pos.mpr hq) (sub_pos.mpr ht)).le h]
  have hex : m = -(q+t)*((q+t)/2-1/3)^2 - (1-q-t-1/9)*(q-t)^2/4 := by
    linarith only [hid]
  have hw : 0 < q+t := by linarith
  have hx := mul_nonneg hw.le (sq_nonneg ((q+t)/2-1/3))
  have hy := mul_nonneg hu.le (sq_nonneg (q-t))
  have heq : q = t := by
    by_contra h
    linarith [mul_pos hu (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]
  have heq' : (q+t)/2 = 1/3 := by
    by_contra h
    linarith [mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]
  have hz : m = 0 := by linarith
  unfold m at hz
  have hA : A = 0 := by nlinarith
  have hB : B = 0 := by nlinarith
  rw [hA,hB] at hz
  exact ⟨by linarith, by linarith, hA,hB,by linarith⟩

/-- Equality in the price bound is impossible given the two inputs
from the forced binary split and the tree lower estimate on γ. -/
theorem strict_endpoint {γ d q t A B J : ℝ} (hd : d ≤ 1/9)
    (hb : BottomBalance d q t A B J) (hg : 3/512 < γ)
    (hchild : d = 1/9 → q = 1/3 → t = 1/3 → A = 0 → B = 0 →
      (8/9)/3 + 8*γ*(8/9)^4 ≤ 236/729 + 8*γ*(4/9)^4) :
    d < 1/9 := by
  rcases hd.eq_or_lt with h | h
  · subst d
    obtain ⟨hq,ht,ha,hb',_⟩ := endpoint_cuts hb
    linarith [hchild rfl hq ht ha hb']
  · exact h

end Colouring.Sharp
