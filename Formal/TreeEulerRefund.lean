module

public import Mathlib

@[expose] public section


/-! W07 Euler (3) with the area term retained. The bound is used only
in the original orientation. -/

namespace Colouring.Weighted

theorem spacing_loss {h L z δ : ℝ} (hh : 0.084 ≤ h) (hh' : h ≤ 0.125)
    (hz : 0 ≤ z) (hz' : z ≤ 0.068) (hl : 1.323 ≤ L) (hd : L*|δ| ≤ 9*z^2/32) :
    -(9*(1-z)*z^2/64) ≤
      δ*(-L*(1-z)/2 + (h+(1+z)/2)*z/2) + δ^2*(4*L/3+h+(1+z)/2) := by
  have hp := mul_nonneg (sq_nonneg δ)
    (show 0 ≤ 4*L/3+h+(1+z)/2 by linarith only [hl,hh,hz])
  have hz₀ : 0 ≤ 1-z := by linarith only [hz']
  have ht := mul_nonneg (show 0 ≤ h+(1+z)/2 by linarith only [hh,hz]) hz
  have hl' : 0 ≤ L*(1-z)-(h+(1+z)/2)*z := by
    linarith only [mul_le_mul_of_nonneg_right hl hz₀,
      mul_le_mul_of_nonneg_right hh' hz,hz',mul_le_mul_of_nonneg_right hz' hz]
  linarith only [hp,mul_le_mul_of_nonneg_right (le_abs_self δ) hl',
    mul_nonneg (abs_nonneg δ) ht,mul_le_mul_of_nonneg_right hd hz₀]

theorem retained {h z H c N q j L δ Q A : ℝ}
    (hh : 0.084 ≤ h) (hh' : h ≤ 0.125) (hz : 0 ≤ z) (hz' : z ≤ 0.068)
    (hN : 3.90 ≤ N) (hl : 1.323 ≤ L) (hd : L*|δ| ≤ 9*z^2/32)
    (hH : H=h+z/2) (hc : c=h+z) (hj : j=q-c)
    (he : -c*A = 4*Q-1/6+h^3/12-h/4+
       z*(h^2/4-h/8+N/16-5/16)+z^2*(3*h/16+N/16-7/32)+z^3/96+
       c*(q-(1+h)/2-z)^2+δ*(-L*(1-z)/2+(h+(1+z)/2)*z/2)+δ^2*(4*L/3+h+(1+z)/2)) :
    1.5*H-(24*Q-1) ≥ 0.22*z+0.00029+6*c*(max (0.5-H/2+z/4-j) 0)^2+6*c*A := by
  have h₀ : 0 ≤ c := by linarith only [hc,hh,hz]
  have hw : (max (0.5-H/2+z/4-j) 0)^2 ≤ (q-(1+h)/2-z)^2 := by
    rw [show 0.5-H/2+z/4-j = -(q-(1+h)/2-z) by linarith only [hH,hc,hj]]
    rcases le_total (-(q-(1+h)/2-z)) 0 with h|h
    · rw [max_eq_right h,zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    rw [max_eq_left h,neg_sq]
  have hd' := spacing_loss hh hh' hz hz' hl hd
  have h₁ : 0.00029 ≤ h^3/2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.084) hh 3]
  have h₂ : 0.3375-0.75*0.125+1.5*(0.125:ℝ)^2 ≤ 0.75+6*(h^2/4-h/8+N/16-5/16) := by
    linarith only [hN,mul_nonneg (sub_nonneg.mpr hh') (show 0 ≤ 0.375-h by linarith only [hh'])]
  have h₃ : 3*0.084/16+3.90/16-(7:ℝ)/32 ≤ 3*h/16+N/16-7/32 := by linarith only [hh,hN]
  linarith only [he,hH,h₁,hd',hz,mul_le_mul_of_nonneg_right h₂ hz,
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg z),mul_le_mul_of_nonneg_left hw h₀,
    pow_nonneg hz 3,mul_le_mul_of_nonneg_right hz' hz]

theorem reimburse {H Q z c A T : ℝ} (ha : 0 ≤ A) (hc : 0.10395 ≤ c)
    (he : 0.22*z+0.00029+6*c*T^2+6*c*A ≤ 1.5*H-(24*Q-1)) :
    1.44*(0.22*z+0.00029+6*c*T^2) + 0.83*A ≤ 1.44*(1.5*H-(24*Q-1)) := by
  have hx : 0.83 ≤ 8.64*c := by linarith only [hc]
  linarith only [he,mul_le_mul_of_nonneg_right hx ha]

#print axioms retained
#print axioms reimburse
end Colouring.Weighted
