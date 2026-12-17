module

public import SharpWeightedPlanes

@[expose] public section


/-! W08. The secant of the reciprocal of the full initial length
bounds the band displacement in the two limiting regimes. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize

lemma secant {a b c:ℝ} (μ X:ℝ) (ha:0<a) (hl:a≤c) (hr:c≤b) :
    μ*X-μ^2*(a+b-c)/(16*a*b) ≤ 4*c*X^2 := by
  have hc := ha.trans_le hl
  have hb := hc.trans_le hr
  field_simp
  apply le_of_mul_le_mul_left _ hc
  linarith only [mul_nonneg (mul_nonneg ha.le hb.le) (sq_nonneg (8*c*X-μ)),
    mul_nonneg (sq_nonneg μ) (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hr))]

variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a
lemma beta_lower : 0.35<j+h+z := by
  by_contra! h'
  have step (x:ℝ) (hx:0≤x) (hl:x≤1/2-H/2+z/4-j) : 0.10395+4*H*x^2<H := by
    have he := mul_le_mul (show H≤h+z by linarith only [a.midpoint,a.zp])
      (pow_le_pow_left₀ hx hl 2) (sq_nonneg _) a.cp.le
    linarith only [a.approx,he,mul_nonneg a.cp.le a.ga,a.zp]
  have hw : 0.12375<H := by
    linarith only [step 0.2 (by norm_num) (by linarith only [a.midpoint,a.coarse,a.zp,h'])]
  linarith only [step 0.211875 (by norm_num) (by linarith only [a.midpoint,hw,a.zp,h']),a.capH]

lemma narrow : z<0.068 := by
  by_contra! hz
  have hh : h≤0.093 := by linarith only [a.capH,a.midpoint,hz]
  have h₀ : 0.10395+0.1648*z+4*(h+z)*(1/2-H/2+z/4-j)^2 < H := by
    linarith only [a.sharpen hh,mul_nonneg a.cp.le a.ga]
  have hs := secant (a:=0.149) (b:=0.166) (c:=h+z) 0.114 (1/2-H/2+z/4-j)
    (by norm_num) (by linarith only [h₀,hz,a.midpoint,mul_nonneg a.cp.le (sq_nonneg (1/2-H/2+z/4-j))]) (by linarith only [a.capC])
  norm_num at hs
  have hw := plane (H:=H) (μ:=0) (s:=0.218) 0.1205 0.366 a.jp a.ip (by norm_num) le_rfl
    (by linarith only [a.right_bound,a.cp])
  linarith only [hw,a.shape,a.support2 (by linarith only [hz]),h₀,hs,a.midpoint,
    mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr a.small.le),a.capH,a.coarse,hz,a.small]

lemma high : 0.084<h := by
  by_contra! hh
  have hz : 0.055<z := by linarith only [a.coarse,a.midpoint,hh]
  have h₀ : 0.10395+0.1648*z+4*(h+z)*(1/2-H/2+z/4-j)^2 < H := by
    linarith only [a.sharpen (by linarith only [hh]),mul_nonneg a.cp.le a.ga]
  have hs := secant (a:=0.133) (b:=0.152) (c:=h+z) 0.084 (1/2-H/2+z/4-j)
    (by norm_num) (by linarith only [a.tall,hz]) (by linarith only [a.narrow,hh])
  norm_num at hs
  have hw := plane (H:=H) (μ:=0) (s:=0.223) 0.118 0.386 a.jp a.ip (by norm_num) le_rfl
    (by linarith only [a.right_bound,a.cp])
  linarith only [hw,a.shape,a.support2 hz,h₀,hs,a.midpoint,
    mul_nonneg (sub_nonneg.mpr hz.le) (sub_nonneg.mpr a.narrow.le),hh,hz,a.narrow]

lemma upper : h+z<0.161 := by linarith only [a.narrow,a.capH,a.midpoint]
lemma lower : 0.1039<h+z := by linarith only [a.coarse,a.midpoint,a.zp]

#print axioms high
#print axioms beta_lower
end Given
end Colouring.Continuum.Residual.Localize
