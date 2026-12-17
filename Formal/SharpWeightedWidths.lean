module

public import SharpWeightedRange

@[expose] public section


/-! W08. Independent integrated-width tests, preserving the dependence
on the first charge for their subsequent combination. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize

private lemma curved {c t:ℝ} (hc:0<c) (hu:c≤0.161) (ht:1≤t) :
    (3*0.0020639*t/0.1142^2-2*0.0020639*c/0.1142^3+18*(c-t*0.1142)^2)*c^2 ≤
      0.0020639*t^3 := by
  have he : 18*c^2 ≤ 0.0020639*t/0.1142^2+2*0.0020639*c/0.1142^3 := by
    norm_num
    linarith only [ht,hu,mul_le_mul_of_nonneg_right hu hc.le]
  have hw := mul_le_mul_of_nonneg_right he (sq_nonneg (c-t*0.1142))
  norm_num at hw ⊢
  linarith only [hw]

private lemma short_price {c:ℝ} (hc:0.1039<c) (X:ℝ) :
    0.1345*X-0.1345^2*(2*0.1142-c)/(16*0.1142^2)-
      0.1345*6.5*(c-0.1142)^2 ≤ 4*c*X^2 := by
  apply le_of_mul_le_mul_left _ (show 0<c by linarith only [hc])
  have he : 0.1345^2/(16*0.1142^2) ≤ 0.1345*6.5*c := by
    norm_num
    linarith only [hc]
  have hw := mul_le_mul_of_nonneg_right he (sq_nonneg (c-0.1142))
  norm_num at hw ⊢
  linarith only [hw,sq_nonneg (8*c*X-0.1345)]

variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

lemma first_estimate :
    (4*0.24*(0.093-0.011/0.333)/0.1035)*(h+z)*(A-0.011) <
    H^2-i*j*(1-2*H-i-j)+0.011*i-0.072*z^2 := by
  have hs := secant (a:=0.1039) (b:=0.161) (c:=h+z) 0.1035 (1/2-H/2+z/4-j)
    (by norm_num) a.lower.le a.upper.le
  have hw := plane (H:=H) (μ:=0.011/0.333^2) (s:=0.24) 0.115 0.333 a.jp a.ip
    (by norm_num) (by norm_num) (by norm_num;linarith only [a.right_bound,a.cp])
  norm_num at hs hw ⊢
  linarith only [hw,hs,a.support3,a.estimate,a.midpoint,a.zp,a.capH,a.coarse,
    mul_le_mul_of_nonneg_right a.narrow.le a.zp.le,
    mul_nonneg (add_nonneg a.hp.le (show (0:ℝ)≤0.23 by norm_num)) (sq_nonneg (h-0.115))]

lemma first_width : A<0.011 := by
  by_contra! h'
  have he := a.first_estimate
  have hp := mul_nonneg a.cp.le (sub_nonneg.mpr h')
  norm_num at he
  linarith only [a.shapeA,he,hp,mul_nonneg a.ip.le (sub_nonneg.mpr h')]

lemma first_line :
    0.6*(h+z)*(A-0.011)<H^2-i*j*(1-2*H-i-j)+0.011*i-0.072*z^2 := by
  have he := a.first_estimate
  norm_num at he
  linarith only [he,mul_nonneg a.cp.le (sub_nonneg.mpr a.first_width.le)]

lemma second_product :
    3*0.0020639*(1+2.85*z)/0.1142^2-(2*0.0020639/0.1142^3+2/3)*(h+z)+z/2+
      9*(H-0.1142)^2-18*0.031*z^2 < i*j := by
  have hw := curved a.cp a.upper.le (show 1≤1+2.85*z by linarith only [a.zp])
  have he : 3*0.0020639*(1+2.85*z)/0.1142^2-(2*0.0020639/0.1142^3+2/3)*(h+z)+z/2+
      18*((h+z)-(1+2.85*z)*0.1142)^2 < i*j := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg (h+z))
    norm_num at hw ⊢
    linarith only [hw,a.stronger,a.product]
  rw [a.midpoint]
  linarith only [he,sq_nonneg z,sq_nonneg (h+z/2-0.1142+2*(0.5-2.85*0.1142)*z)]

lemma second_line :
    0.4*(h+z)*A < H^2-i*j*(1-2*H-i-j)+0.011*j-0.072*z^2 := by
  have hs := short_price a.lower (1/2-H/2+z/4-j)
  have hw := plane (H:=H) (μ:=0) (s:=0.279) 0.1142 0.295 a.jp a.ip
    (by norm_num) le_rfl (by linarith only [a.right_bound,a.cp])
  have ht := a.second_product
  have he : (h+z-0.1142)^2 ≤ 2*(H-0.1142)^2+z^2/2 := by
    rw [a.midpoint]
    linarith only [sq_nonneg (h-0.1142)]
  norm_num at ht hs hw
  linarith only [hw,ht,hs,he,a.estimate,a.midpoint,a.zp,mul_nonneg a.cp.le a.ga,
    mul_le_mul_of_nonneg_right a.narrow.le a.zp.le,sq_nonneg (H-0.1142),
    sq_nonneg (H-0.1142+0.003),sq_nonneg (H-0.1142-0.003),
    mul_nonneg (add_nonneg a.hp.le (show (0:ℝ)≤0.2284 by norm_num)) (sq_nonneg (h-0.1142))]

lemma second_width : B<0.011 := by
  by_contra! h'
  linarith only [a.second_line,a.shapeB,mul_nonneg a.cp.le a.ga,
    mul_nonneg a.jp.le (sub_nonneg.mpr h')]

#print axioms first_width
#print axioms second_width
end Given
end Colouring.Continuum.Residual.Localize
