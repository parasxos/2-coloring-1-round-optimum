module

public import SharpChildReversed

@[expose] public section


/-! W13. The Euler inequality sharply limits both areas for
a small original second arm. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B x m : ℝ}

namespace Given
variable (d:Given N z h e κ H i j A B)
include d
lemma strong_approx :
    0.104+0.15*z+4*(h+z)*(A+(1/2-H/2+z/4-j)^2) < H := by
  linarith only [d.estimate,pow_le_pow_left₀ (by norm_num) d.high.le 3]

lemma height_quarter (hj:j≤0.25) : 0.1208+0.24*z+0.48*A<H := by
  have hu := pow_le_pow_left₀ (show (0:ℝ)≤0.1867 by norm_num)
    (show 0.1867≤1/2-H/2+z/4-j by linarith only [hj,d.capH,d.zp]) 2
  have hw := mul_le_mul_of_nonneg_left hu d.cp.le
  have he : 0.1208+0.24*z+0.48*A<H := by
    have hh : 0.12<h+z := by
      linarith only [d.strong_approx,hw,d.midpoint,d.zp,mul_nonneg d.cp.le d.ga]
    linarith only [d.strong_approx,hw,d.midpoint,d.zp,d.ga,mul_le_mul_of_nonneg_right hh.le d.ga]
  exact he

lemma quarter_small (hj:j≤0.25) : z<0.025 := by
  linarith only [d.height_quarter hj,d.ga,d.capH]

lemma quarter_credit (hj:j≤0.25) : credit i j h H z e < 0.00157-0.115*A := by
  have he : H^2 > 0.1208^2+2*0.1208*(0.24*z+0.48*A) := by
    linarith only [d.height_quarter hj,sq_nonneg (H-0.1208)]
  have hu : i*j*(1-2*H-i-j)≤j*(0.7584-j)^2/4 := by
    linarith only [mul_nonneg d.jp.le (sq_nonneg (2*i-(0.7584-j))),
      mul_le_mul_of_nonneg_left (show 0.1208≤H by
        linarith only [d.height_quarter hj,d.zp,d.ga]) (mul_nonneg d.ip.le d.jp.le)]
  have hv : j*(0.7584-j)^2≤0.25*(0.7584-0.25)^2 := by
    linarith only [hj,sq_nonneg (0.25-j),pow_nonneg (sub_nonneg.mpr hj) 3]
  linarith only [d.upper_credit,he,hu,hv,d.ga,d.zp,mul_le_mul_of_nonneg_left d.narrow.le d.zp.le]

lemma quarter_arm (hj:j≤0.25) : 0.17< i-z := by
  by_contra! h'
  have hu : i*j*(1-2*H-i-j)≤(0.17+z)*0.25*(0.3384-z) := by
    have hl := d.quarter_small hj
    have hh : 0.1208≤H := by linarith only [d.height_quarter hj,d.zp,d.ga]
    have hi : i≤0.17+z := by linarith only [h']
    have hv : i*(0.7584-i-j)≤(0.17+z)*(0.7584-(0.17+z)-j) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hi) (show 0≤0.7584-i-(0.17+z)-j by
        linarith only [hl,hj,hi])]
    have hj' : j*(0.7584-(0.17+z)-j)≤0.25*(0.7584-(0.17+z)-0.25) := by
      linarith only [mul_nonneg (sub_nonneg.mpr hj) (show 0≤0.7584-(0.17+z)-j-0.25 by
        linarith only [hl,hj])]
    linarith only [mul_le_mul_of_nonneg_left hv d.jp.le,
      mul_le_mul_of_nonneg_left hj' (show 0≤0.17+z by linarith only [d.zp]),
      mul_le_mul_of_nonneg_left hh (mul_nonneg d.ip.le d.jp.le)]
  linarith only [hu,d.shape,d.height_quarter hj,d.ga,d.zp,sq_nonneg z,sq_nonneg (H-0.1208)]

lemma quarter_widths (hj:j≤0.25) : B<0.007 ∧ 0.285*A+0.196*B<0.00157 := by
  have hh : 0.387≤1-i-j := by linarith only [hj,d.difference_lower,d.quarter_small hj]
  have hw : credit i j h H z e < 0.00157-0.115*A := d.quarter_credit hj
  constructor
  · have hb : j*B≤credit i j h H z e := d.shellB
    linarith only [hb,hw,d.ga,mul_le_mul_of_nonneg_right d.jmin.le d.gb]
  have hk : 0<1-i-j := by linarith only [hh]
  have hu := d.shell
  change _ ≤ (1-i-j)*credit i j h H z e at hu
  apply lt_of_mul_lt_mul_left _ hk.le
  have hv : 0.011 ≤ (j-0.196)*(1-i-j) :=
    le_trans (by norm_num) (mul_le_mul (show 0.029≤j-0.196 by linarith only [d.jmin])
      hh (by norm_num) (by linarith only [d.jmin]))
  linarith only [hu,mul_lt_mul_of_pos_left hw hk,mul_le_mul_of_nonneg_right hv d.gb,
    mul_le_mul_of_nonneg_right d.first_width.le d.gb,mul_le_mul_of_nonneg_right
      (show 0.17≤ i by linarith only [d.quarter_arm hj,d.zp]) (mul_nonneg hk.le d.ga)]

#print axioms quarter_widths
end Given
end Colouring.Continuum.Residual.Localize
