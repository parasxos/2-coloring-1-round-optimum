module

public import SharpWeightedDelete

@[expose] public section


/-! W08. Two supporting inequalities. The parameter μ accounts for an
additional linear charge on the width opposite the chosen arm. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize

private lemma amgm {t m p c s:ℝ} (ht:0<t) (hm:0< m) (hc:0<c) (hs:0< s)
    (hp:4*m^3≤27*p*s^2) : m*t*c^2 ≤ p*t^3+s*c^3 := by
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith only [mul_le_mul_of_nonneg_right hp (pow_nonneg ht.le 3),
    mul_nonneg (sq_nonneg (3*s*c-2*m*t))
      (show 0≤3*s*c+m*t from by positivity)]

set_option maxHeartbeats 600000 in
lemma plane {H b w s μ:ℝ} (x y:ℝ) (hb:0<b) (hw:0<w) (hs:0< s)
    (hd:0≤μ) (hp:b*(1-μ)^2+4*s^2≤4*(1-μ)*s) :
    2*(x+y*s)*H+(2*x-1+y+2*s+μ*y)*(b*w)+(s*(y-s)-μ*y*s)*b-
      x^2-2*x*y*s-y^2*s+μ*y^2*s ≤ H^2-b*w*(1-2*H-b-w)+μ*y^2*w := by
  let r := b*w-y*s
  have hc : 0 ≤ (1-b)*r^2+(b*(1-μ)-2*s)*(b-y)*r+s^2*(b-y)^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0<4*s^2 by positivity)
    linarith only [sq_nonneg (2*s^2*(b-y)+(b*(1-μ)-2*s)*r),
      mul_nonneg (mul_nonneg hb.le (sub_nonneg.mpr hp)) (sq_nonneg r)]
  have he := mul_nonneg hb.le (sq_nonneg (H-x+r))
  have h₀ : 0 ≤ μ*b*w*(b-y)^2 := by positivity
  apply le_of_mul_le_mul_left _ hb
  unfold r at hc he
  linarith only [hc,he,h₀]

variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

lemma cubic {p u l m:ℝ} (_hp:0<p) (hu:0<u) (hl:2/3<l) (hm:0< m)
    (ha:4*m^3 ≤ 27*p*(l-2/3)^2)
    (hc:p*(1+u*z)^3≤0.0020639+0.017695*z+0.062*z^2) :
    m*(1+u*z)-l*(h+z)+z/2 < i*j := by
  have hy := amgm (add_pos one_pos (mul_pos hu a.zp)) hm a.cp (sub_pos.mpr hl) ha
  apply lt_of_mul_lt_mul_left _ (sq_nonneg (h+z))
  linarith only [hy,hc,a.product]

lemma support : 0.4225-3*H+0.20835*z < i*j := by
  have he := a.cubic (p:=0.002056) (u:=2.86) (m:=0.4225) (l:=3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      linarith only [a.zp,sq_nonneg z,mul_le_mul_of_nonneg_right a.small.le (sq_nonneg z)])
  linarith only [he,a.midpoint]

lemma support2 (hz:0.055<z) : 0.3728-2.6*H+0.288576*z < i*j := by
  have he := a.cubic (p:=0.002056) (u:=2.92) (m:=0.3728) (l:=2.6)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by
      have hh := mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr a.small.le)
      linarith only [mul_nonneg a.zp.le hh,mul_le_mul_of_nonneg_left hz.le a.zp.le,a.zp])
  linarith only [he,a.midpoint]

lemma stronger : 0.0020639*(1+2.85*z)^3 ≤ 0.0020639+0.017695*z+0.062*z^2 := by
  linarith only [a.zp,sq_nonneg z,mul_le_mul_of_nonneg_right a.small.le (sq_nonneg z)]

lemma support3 : 0.468-3.38*H+0.1438*z < i*j := by
  have he := a.cubic (p:=0.0020639) (u:=2.85) (m:=0.468) (l:=3.38)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a.stronger
  linarith only [he,a.midpoint]

lemma left_bound : 0.28< i+h := by
  by_contra! h'
  have he := plane (H:=H) (μ:=0) (s:=0.36) 0.12 0.18 a.ip a.jp (by norm_num) le_rfl
    (by linarith only [a.left.2,a.hp])
  linarith only [he,a.shape,a.support,h',a.coarse,a.midpoint,a.zp,a.small,
    mul_le_mul_of_nonneg_left a.small.le a.zp.le]

lemma right_bound : j+h+z<0.56 := by
  by_contra! h'
  have he := plane (H:=H) (μ:=0) (s:=0.24) 0.115 0.42 a.jp a.ip (by norm_num) le_rfl
    (by linarith only [a.right.2,a.cp])
  linarith only [he,a.shape,a.support,h',a.capH,a.midpoint,a.zp,a.small,
    mul_le_mul_of_nonneg_left a.small.le a.zp.le]

#print axioms support2
#print axioms left_bound
#print axioms right_bound
end Given
end Colouring.Continuum.Residual.Localize
