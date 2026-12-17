module

public import SharpJointData
public import SharpChildAxes

@[expose] public section


/-! K01. The parent exchange forces a definite gap when the shorter
side is flat. The orientation opposite to the external strip is excluded
by the strict rise bound in that direction. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Given
variable {N z h e κ H i j A B : ℝ} (a:Given N z h e κ H i j A B)
include a

lemma axis_ineq :
    z*(A+axisConstant N z h e j) ≤ (h+z)*((j+z-i)*(1-h-z-i-j)+B-A) := by
  have hp:=a.zp
  unfold axisConstant
  field_simp
  linarith only [a.exchange]

lemma axis_strong :
    1.8*(h+z)*(1-h-z-i-j)<axisConstant N z h e j := by
  have hw : ((N-1-z)/2-h)*(e/z-3/4)≤9*z/32 := by
    have hz := a.zp
    field_simp
    linarith only [(abs_le.mp a.spacing).2]
  have hl : 1-h-z-i-j≤1.355-2*(j+h+z) := by
    linarith only [a.cap,a.difference_upper]
  unfold axisConstant
  linarith only [hw,a.Nlo,a.narrow,a.upper,
    mul_le_mul_of_nonneg_left hl a.cp.le,sq_nonneg (j+h+z-0.5-0.2*(h+z)),
    sq_nonneg (0.161-(h+z))]

lemma match_gap (hb:B=0) :
    1.8*z<j+z-i := by
  have hk:0<1-h-z-i-j := by linarith only [a.sum,a.midpoint,a.hp]
  apply lt_of_mul_lt_mul_left _ (mul_pos a.cp hk).le
  have hw:=a.axis_ineq
  rw [hb] at hw
  linarith only [hw,mul_nonneg a.zp.le a.ga,mul_nonneg a.cp.le a.ga,
    mul_lt_mul_of_pos_left a.axis_strong a.zp]

lemma match_reverse (ha:A=0) (hd:j+z≤ i)
    (hb:B≤(i-(j+z))*(1-i-j-h*j/(j+z))) : False := by
  have hk : 0<j+z:=add_pos a.jp a.zp
  have he : h+z-h*j/(j+z)≤2*z := by
    field_simp
    linarith only [mul_nonneg a.zp.le (show 0≤j+z-h by linarith only [a.jmin,a.cap,a.zp])]
  have hw:=a.axis_ineq
  rw [ha] at hw
  have h₁ : z*axisConstant N z h e j ≤ (h+z)*((i-(j+z))*(h+z-h*j/(j+z))) := by
    linarith only [hw,mul_le_mul_of_nonneg_left hb a.cp.le]
  have h₂ : (h+z)*(i-(j+z)) ≤ 0.161*0.045 :=
    mul_le_mul a.upper.le (by linarith only [a.difference_lower]) (sub_nonneg.mpr hd) (by norm_num)
  linarith only [h₁,mul_le_mul_of_nonneg_left he (mul_nonneg a.cp.le (sub_nonneg.mpr hd)),
    mul_le_mul_of_nonneg_right h₂ a.zp.le,mul_lt_mul_of_pos_left a.axis_pos a.zp,a.zp]

#print axioms match_gap
#print axioms match_reverse
end Colouring.Continuum.Residual.Localize.Given
