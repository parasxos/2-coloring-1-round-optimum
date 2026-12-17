module

public import Sharp

@[expose] public section


/-! E05. The two-variable shell coefficient for shells of length
at least 1.21 times the price. A diagonal comparison at fixed sum
works when the product has negative coefficient. In the other case
use the rectangular constraint or nonnegativity. -/
namespace Colouring.Sharp.Child
noncomputable section

def slope (z u : ℝ) := max (1-z*u) 0 / (1-u)

lemma slope_nonneg {z u : ℝ} (hu : u ≤ 1) : 0 ≤ slope z u :=
  div_nonneg (le_max_right _ _) (sub_nonneg.mpr hu)

lemma slope_le {z u : ℝ} (hz : 1 ≤ z) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    slope z u ≤ 1 := by
  rcases hu'.eq_or_lt with rfl | h
  · simp [slope]
  exact (div_le_one (sub_pos.mpr h)).mpr
    (max_le (sub_le_sub_left (le_mul_of_one_le_left hu hz) 1) (sub_nonneg.mpr hu'))

private lemma diagonal {z x : ℝ} (hz : 1.21 ≤ z) (hx : x ≤ 2) :
    0 ≤ (1-z*x)*(1-x) + x^2/4*(1-z*x+z*(z-1)*(2-x)) := by
  have hp : 0 < z := by linarith
  have hh : 0 ≤ 4*z^2-4*z-1 := by nlinarith
  have hd : 0 ≤ 1-x/2-2*z*(x/2)*(1-z*(x/2)) := by
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos hp)
    linarith only [sq_nonneg (2*z^2*x-(1+2*z)),hh]
  linarith only [mul_nonneg hd (show 0 ≤ 1-x/2 by linarith)]

private lemma polynomial {z u v : ℝ} (hz : 1.21 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (hzu : z*u ≤ 1) (hzv : z*v ≤ 1) :
    z*(v*(1-z*u)*(1-v)+u*(1-z*v)*(1-u)) ≤ (1-u)*(1-v) := by
  let x := u+v
  let c := 1-z*x+z*(z-1)*(2-x)
  have he : 0 ≤ (1-z*x)*(1-x)+u*v*c := by
    rcases le_total c 0 with hc|hc
    · have h := diagonal hz (show x ≤ 2 by unfold x; linarith)
      change 0 ≤ (1-z*x)*(1-x)+x^2/4*c at h
      exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right
        (show u*v ≤ x^2/4 by unfold x; nlinarith [sq_nonneg (u-v)]) hc))
    rcases le_total (z*x) 1 with l|l
    · have hl : x ≤ 1 := by nlinarith [show 0 ≤ x from add_nonneg hu hv]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr hl))
        (mul_nonneg (mul_nonneg hu hv) hc)
    have h₀ : z*x-1 ≤ z^2*(u*v) := by
      unfold x
      linarith only [mul_nonneg (sub_nonneg.mpr hzu) (sub_nonneg.mpr hzv)]
    apply nonneg_of_mul_nonneg_left _ (sq_pos_of_pos (show 0 < z by linarith))
    have ha := mul_le_mul_of_nonneg_right h₀ hc
    unfold c at *
    linarith only [ha,mul_nonneg (sub_nonneg.mpr l) (sq_nonneg (z-1))]
  unfold c x at he
  linarith only [he]

lemma slopes_le {z u v b : ℝ} (hz : 1.21 ≤ z)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : u ≤ 1) (hv' : v ≤ 1)
    (hbu : u ≤ 1-b) (hbv : v ≤ 1-b) (hb : 1/z ≤ 1-b) :
    v*slope z u + u*slope z v ≤ 1-b := by
  have hz' : 1 ≤ z := by linarith
  rcases le_or_gt 1 (z*u) with e|e
  · rw [show slope z u = 0 by simp [slope,max_eq_right (sub_nonpos.mpr e)],mul_zero,zero_add]
    exact (mul_le_of_le_one_right hu (slope_le hz' hv hv')).trans hbu
  rcases le_or_gt 1 (z*v) with g|g
  · rw [show slope z v = 0 by simp [slope,max_eq_right (sub_nonpos.mpr g)],mul_zero,add_zero]
    exact (mul_le_of_le_one_right hv (slope_le hz' hu hu')).trans hbv
  have h₁ : 0 < 1-u := sub_pos.mpr ((le_mul_of_one_le_left hu hz').trans_lt e)
  have h₂ : 0 < 1-v := sub_pos.mpr ((le_mul_of_one_le_left hv hz').trans_lt g)
  have h₃ : 0 < z := by linarith
  apply le_trans _ hb
  unfold slope
  rw [max_eq_left (sub_nonneg.mpr e.le),max_eq_left (sub_nonneg.mpr g.le),
    ← mul_div_assoc,← mul_div_assoc,div_add_div _ _ h₁.ne' h₂.ne',
    div_le_div_iff₀ (mul_pos h₁ h₂) h₃]
  linarith only [polynomial hz hu hv hu' hv' e.le g.le]

#print axioms slopes_le
end
end Colouring.Sharp.Child
