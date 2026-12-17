module

public import Mathlib

@[expose] public section


/-! Z08 without the interval enumeration. See alt-plateaus.md at 72d0ca1.
Here s denotes √ρ and y denotes 1-ξ. -/
namespace Colouring.Sharp

/-- If the extreme two lengths are l and Rl, the third is 1-l-Rl. -/
theorem plateau_ratio {l R κ : ℝ} (hl : 0 < l) (hr : 1 ≤ R) (hu : 0 < 1-l-R*l)
    (hk : 0.954 < 27*κ) :
    0.954*(R+1/R+2)/4 ≤ κ/(l*(R*l)*(1-l-R*l)) := by
  have hr' : 0 < R := by linarith
  apply (le_div_iff₀ (by positivity)).mpr
  rw [show 0.954*(R+1/R+2)/4*(l*(R*l)*(1-l-R*l)) =
    0.954/4 * ((l+R*l)^2 * (1-(l+R*l))) by field_simp; ring]
  linarith only [hk,mul_nonneg (sq_nonneg (l+R*l-2/3))
    (show 0 ≤ l+R*l+1/3 by positivity)]

private theorem beta_bound {s y R U : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (hy : 0 ≤ y) (hy' : y ≤ 1)
    (hr : 1 ≤ R) (hu : U = R + 1/R) (hu' : 2 ≤ U)
    (h : 0.954*(U+2)/4 ≤ (1+y)*s^2) :
    (1-s)/(1+s)*(1+(1-y)*R) < 0.026 + 0.54*y := by
  have hR : 0 < R := by linarith
  have H : 0 ≤ 1+(1-y)*R := by linarith [mul_nonneg (sub_nonneg.mpr hy') hR.le]
  have h1 : 4*0.954*(1-s)/(1+s) ≤ 1+y-0.954*(U+2)/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    let V := 0.954*(U+2)/4
    have hc : 0.954 ≤ V := by unfold V; linarith

    have hh := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hs')
    have h2 := mul_le_mul_of_nonneg_right (show V ≤ (1+y)*s^2 from h) (sub_nonneg.mpr hs')
    change 4*0.954*(1-s) ≤ (1+y-V)*(1+s)
    linarith only [hh,h2,mul_nonneg (show 0 ≤ 1+y by positivity)
      (mul_nonneg (show 0 ≤ 1+3*s by positivity) (sq_nonneg (1-s))),
      mul_le_mul_of_nonneg_right (show V ≤ (1+y)*s^2 from h) (show 0 ≤ 1+s by positivity)]
  let a := 1+y-0.954
  have ha : 0 < a := by unfold a; linarith
  have h2 : (1+y-0.954*(U+2)/4)*(1+(1-y)*R) ≤ a*(1+0.954-y^2)/0.954 := by
    have hsq := mul_nonneg (sub_nonneg.mpr hy') (sq_nonneg (0.954*(R-1)-2*a))
    have he : U*R = R^2+1 := by rw [hu]; field_simp
    have h3 := congrArg (y * ·) he
    unfold a at *
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hsq,he,h3,hu']
  have h3 := mul_le_mul_of_nonneg_right h1 H
  have h4 : 4*0.954*((1-s)/(1+s)*(1+(1-y)*R)) ≤ a*(1+0.954-y^2)/0.954 := by
    rw [← mul_assoc, ← mul_div_assoc]
    exact h3.trans h2
  rw [le_div_iff₀ (by norm_num)] at h4
  have ha' := mul_nonneg ha.le (sq_nonneg y)
  unfold a at *
  linarith

/-- Scalar conclusion of Z08 from the normalized inequalities of Z07,
using the true extreme ratio R and q/t = r. -/
theorem plateau_gap {s E D R r : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) (he : 0 ≤ E) (hd : 0 ≤ D) (hed : E+D ≤ 1)
    (hr : 1 ≤ r) (hrR : r ≤ R)
    (h1 : 0.954*(R+1/R+2)/4 ≤ (2-(E+D))*s^2)
    (h2 : 0.954*(R+1/R+2)/4 ≤ (1-E)*(1-D)*s^2 +
      (1-s)^2*(1+(E+D)*R) + r*E*(1-E) + (1/r)*D*(1-D)) :
    1/10 < (1-E)*(1-D) - (1-s)/(1+s)*(1+(E+D)*R) := by
  let y := 1-(E+D)
  let U := R+1/R
  let C := (1-E)*(1-D)
  let β := (1-s)/(1+s)*(1+(E+D)*R)
  have hy : 0 ≤ y := sub_nonneg.mpr hed
  have hy' : y ≤ 1 := by unfold y; linarith
  have hr' : 0 < r := by linarith
  have hR : 0 < R := by linarith
  have hu : 2 ≤ U := by unfold U; field_simp; nlinarith [sq_nonneg (R-1)]
  have hu' : r+1/r ≤ U := by
    unfold U
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr hrR) (show 0 ≤ r*R-1 by nlinarith)]
  have hβ : β < 0.026+0.54*y := by
    have hh := beta_bound hs hs' hy hy' (hr.trans hrR) (show U = R+1/R from rfl) hu
      (by unfold y U; linarith)
    rw [show 1-y = E+D by unfold y; ring] at hh
    exact hh
  have hc : E*(1-E) ≤ C-y^2 := by
    have := mul_nonneg hy hd
    unfold C y at *
    linarith
  have hc' : D*(1-D) ≤ C-y^2 := by
    have := mul_nonneg hy he
    unfold C y at *
    linarith
  have ht : r*E*(1-E)+(1/r)*D*(1-D) ≤ U*(C-y^2) := by
    have h0 := (mul_nonneg he (show 0 ≤ 1-E by linarith)).trans hc
    linarith only [mul_le_mul_of_nonneg_right hu' h0, mul_le_mul_of_nonneg_left hc hr'.le,
      mul_le_mul_of_nonneg_left hc' (show 0 ≤ 1/r by positivity)]
  have hi : (1-s)^2*(1+(E+D)*R) = (1-s^2)*β := by unfold β; field_simp; ring
  have h3 : 0.954*(U+2)/4 ≤ C*s^2 + (1-s^2)*β + U*(C-y^2) := by
    unfold U C
    unfold U C at ht
    linarith only [h2,ht,hi]
  change 1/10 < C-β
  by_contra! h
  have h4 := mul_le_mul_of_nonneg_left h (show 0 ≤ U+s^2 by positivity)
  have h5 := mul_lt_mul_of_pos_left hβ (show 0 < 1+U by positivity)
  linarith only [h3,h4,h5, mul_nonneg (show 0 ≤ 1+U by positivity) (sq_nonneg (y-0.405)),
    mul_nonneg (show 0 ≤ U-2 by linarith) (sq_nonneg y),hu,
    pow_le_pow_left₀ hs hs' 2]

end Colouring.Sharp
