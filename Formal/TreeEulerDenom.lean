module

public import Mathlib

@[expose] public section


/-! R11 and R12. A rational tangent gives a uniform quarter bound for
the coefficient of the area of the low cell set. -/
noncomputable section
namespace Colouring.Continuum.Residual.Denom

variable {i j h z s r w h₀ z₀ x C : ℝ}

def H (x : ℝ) := 1.796875+1.953125*x

lemma tangent (hx : 0 ≤ x) : (1-x)*H x^2 ≤ 4 := by
  unfold H
  linarith only [mul_nonneg (sq_nonneg (x-0.36)) (show 0 ≤ 1.56+x by linarith only [hx])]

lemma square (hx : 0 ≤ x) (hx' : x < 1) (hi : 0 < i)
    (hj : 0 < j) (hz : z*(1-x) = x*j) (hc : z*w^2 ≤ C) :
    x*w*H x ≤ i*x+C/(i*j) := by
  have he : i*w*H x*(1-x) ≤ i^2*(1-x)+w^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hx'.le) (sq_nonneg (2*i-w*H x)),
      mul_le_mul_of_nonneg_right (tangent hx) (sq_nonneg w)]
  have he' : (w*H x-i)*i*(1-x) ≤ w^2 := by linarith only [he]
  have hz' : 0 ≤ z := nonneg_of_mul_nonneg_left (hz.trans_ge (mul_nonneg hx hj.le)) (sub_pos.mpr hx')
  rw [← sub_le_iff_le_add',le_div_iff₀ (mul_pos hi hj)]
  linarith only [mul_le_mul_of_nonneg_left he' hz',hc,congrArg (fun y => (w*H x-i)*i*y) hz]

structure Certificate (h₀ z₀ s r w : ℝ) : Prop where
  lower : 0.057 ≤ h₀
  zmin : 0.08 ≤ z₀
  side : 0.21 ≤ 2*h₀+z₀
  rp : 0 ≤ r
  wp : 0 < w
  rs : r^2 ≤ s
  ws : w^2 ≤ h₀*(1+2*r)
  pos : (1+h₀+z₀-1.796875*w)^2 < 7.8125*w*(3*h₀+2*z₀-0.25)

namespace Certificate
variable (b : Certificate h₀ z₀ s r w) (hh : h₀ ≤ h) (hz : z₀ ≤ z)
include b hh hz

lemma floor : z*w^2 ≤ h*(h+z)+s*z^2 := by
  have hz' : 0 ≤ z := by linarith only [b.zmin,hz]
  have hw := b.ws.trans (mul_le_mul_of_nonneg_right hh (show 0 ≤ 1+2*r by linarith only [b.rp]))
  linarith only [sq_nonneg (h-r*z),mul_le_mul_of_nonneg_left hw hz',
    mul_le_mul_of_nonneg_right b.rs (sq_nonneg z)]

lemma positive (hx' : x ≤ 1) :
    1/4 < 3*h+2*z-(1+h+z)*x+x*w*H x := by
  have he : 1/4 < 3*h₀+2*z₀-(1+h₀+z₀)*x+x*w*H x := by
    apply lt_of_mul_lt_mul_left _ b.wp.le
    unfold H
    linarith only [b.pos,sq_nonneg (3.90625*w*x-(1+h₀+z₀-1.796875*w))]
  linarith only [he,hh,hz,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hx'),
    mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hx')]

lemma quarter (hi : 0 < i) (hj : 0 < j) (ht : i+j < 1-2*h-z) :
    1/4 < 2*h+z+(h*(h+z)+s*z^2)/(i*j)-max (z*(1-i-j)-h*j) 0/(j+z) := by
  have hz' : 0 < z := by linarith only [b.zmin,hz]
  have hp := add_pos hj hz'
  rcases le_total (z*(1-i-j)-h*j) 0 with hn|hn
  · rw [max_eq_right hn,zero_div,sub_zero]
    have hu : i*j ≤ 0.79^2/4 := by
      have hw : i+j≤0.79 := by linarith only [ht,b.side,hh,hz]
      linarith only [pow_le_pow_left₀ (add_pos hi hj).le hw 2,sq_nonneg (i-j)]
    have hc := mul_le_mul (b.lower.trans hh) (add_le_add (b.lower.trans hh) (b.zmin.trans hz))
      (by norm_num) (by linarith only [b.lower,hh])
    have hs : 0.04 < (h*(h+z)+s*z^2)/(i*j) := by
      rw [lt_div_iff₀ (mul_pos hi hj)]
      linarith only [hu,hc,mul_nonneg ((sq_nonneg r).trans b.rs) (sq_nonneg z)]
    linarith only [hs,b.side,hh,hz]
  rw [max_eq_left hn]
  let x := z/(j+z)
  have hx : 0 ≤ x := div_nonneg hz'.le hp.le
  have hx' : x<1 := (div_lt_one hp).mpr (by linarith only [hj])
  have he : z*(1-x) = x*j := by unfold x;field_simp;ring
  have he' : (z*(1-i-j)-h*j)/(j+z) = (1+h+z)*x-i*x-h-z := by
    unfold x
    field_simp
    ring
  linarith only [he',square hx hx' hi hj he (b.floor hh hz),b.positive hh hz hx'.le]

#print axioms quarter
end Certificate
end Colouring.Continuum.Residual.Denom
