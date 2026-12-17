module

public import SharpChildLargePay

@[expose] public section


/-! W13. The short original arm. Lower tangents for the reciprocal
square in deletion combine with supporting planes for the shell.
All bounds below are exact inequalities, with no interval computation. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
namespace Given
variable (d:Given N z h e κ H i j A B)
include d
lemma support_curve :
    0.0020639*(1+2.85*z+z^2)^3 ≤ 0.0020639+0.017695*z+0.062*z^2 := by
  have hh (n:ℕ) : z^(n+2) ≤ 0.068^n*z^2 := by
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ d.zp.le d.narrow.le n) (sq_nonneg _)
  have he := mul_le_mul_of_nonneg_left d.narrow.le d.zp.le
  have h₁ := hh 1
  have h₂ := hh 2
  have h₃ := hh 3
  have h₄ := hh 4
  norm_num at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄,he,d.zp]

lemma tangent (v u:ℝ) (hv:0<v) :
    3*v*(0.0020639/v^3)*(1+(2.85+2*u)*z-u^2) -
      (2*(0.0020639/v^3)+2/3)*(H+z/2)+z/2 < i*j := by
  let t:=1+2.85*z+z^2
  let c:=h+z
  have ht : 0<t := by unfold t;have := d.zp;positivity
  have hc : 0<c := d.cp
  have he : (3*v*(0.0020639/v^3)*t-2*(0.0020639/v^3)*c)*c^2 ≤
      0.0020639*t^3 := by
    field_simp
    linarith only [mul_nonneg (sq_nonneg (v*t-c)) (show 0≤v*t+2*c from by positivity)]
  have hs : 3*v*(0.0020639/v^3)*t -
      (2*(0.0020639/v^3)+2/3)*c+z/2 < i*j := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg c)
    unfold c t at *
    linarith only [he,d.support_curve,d.product]
  unfold c t at hs
  rw [d.midpoint]
  linarith only [hs,mul_nonneg (show 0≤3*v*(0.0020639/v^3) by positivity) (sq_nonneg (z-u))]

lemma left_support (x y s:ℝ) (hs:0<s) (hu:0.44+4*s^2≤4*s) :
    credit i j h H z e + 2*(x+y*s)*H+(2*x-1+y+2*s)*(i*j)+(s*(y-s))*i ≤
      x^2+2*x*y*s+y^2*s+0.072*0.068*z := by
  have he := plane (H:=H) (μ:=0) (s:=s) x y d.ip d.jp hs le_rfl
    (by linarith only [d.icap,d.narrow,hu,d.left.2,d.high,d.coarse,d.midpoint,d.zp])
  linarith only [he,d.upper_credit,mul_le_mul_of_nonneg_right d.narrow.le d.zp.le]

lemma right_support (x y s:ℝ) (hs:0<s) (hu:0.457+4*s^2≤4*s) :
    credit i j h H z e + 2*(x+y*s)*H+(2*x-1+y+2*s)*(i*j)+(s*(y-s))*j ≤
      x^2+2*x*y*s+y^2*s+0.072*0.068*z := by
  have he := plane (H:=H) (μ:=0) (s:=s) x y d.jp d.ip hs le_rfl
    (by linarith only [d.jcap,hu])
  linarith only [he,d.upper_credit,mul_le_mul_of_nonneg_right d.narrow.le d.zp.le]

lemma bilinear (x:ℝ) : (2*x)*i-x^2-(x+0.017)*z≤ i*(i-z) := by
  linarith only [sq_nonneg (i-x-z/2),mul_le_mul_of_nonneg_left d.narrow.le d.zp.le]

lemma joint_cost : i*A+(j-0.038)*B≤credit i j h H z e := by
  have hk : 0<1-i-j := by linarith only [d.kmin]
  apply le_of_mul_le_mul_left _ hk
  unfold credit
  linarith only [d.shell,mul_le_mul_of_nonneg_right d.first_width.le d.gb,
    mul_le_mul_of_nonneg_right d.kmin.le d.gb,d.gb]

lemma budget (a:ℝ) (ha:a≤j) : 0.155*A+(a-0.038)*B≤credit i j h H z e :=
  (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [d.left_bound,d.cap]) d.ga)
    (mul_le_mul_of_nonneg_right (sub_le_sub ha le_rfl) d.gb)).trans d.joint_cost

lemma weight (h₁:i-z≤0.25) (w:ℝ) (hw:0≤w) (hj:0.318*w+0.038≤j)
    {r:ℝ} (hc:credit i j h H z e< i*r) : A+w*B<r := by
  apply lt_of_mul_lt_mul_left _ d.ip.le
  have hi : i≤0.318 := by linarith only [h₁,d.narrow]
  have he : i*w≤j-0.038 := by linarith only [hj,mul_le_mul_of_nonneg_right hi hw]
  linarith only [hc,d.joint_cost,mul_le_mul_of_nonneg_right he d.gb]

#print axioms tangent
#print axioms weight
end Given
end Colouring.Continuum.Residual.Localize
