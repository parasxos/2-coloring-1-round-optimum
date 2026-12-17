module

public import SharpChildReversePay

@[expose] public section


/-! W13. The upper supporting plane for the shell budget bounds
the price of the second width at the larger cuts. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
namespace Given
variable (d:Given N z h e κ H i j A B)
include d
lemma high_cost_bound : j*B≤0.014968-0.03307*j := by
  have he : j*B≤credit i j h H z e := d.shellB
  linarith only [he,d.upper_credit,d.high_plane,d.narrow]

lemma large_margin : B+j*B/0.104+0.0014 < j*(0.43-j)+0.25*0.104 := by
  norm_num
  rcases le_or_gt j 0.35 with hj|hj
  · linarith only [hj,d.jmin,d.second_width,mul_le_mul_of_nonneg_left d.second_width.le d.jp.le,
      mul_nonneg (sub_nonneg.mpr d.jmin.le) (sub_nonneg.mpr hj)]
  linarith only [hj,d.jcap,d.second_width,d.high_cost_bound,
    mul_nonneg (sub_nonneg.mpr hj.le) (sub_nonneg.mpr d.jcap.le)]

lemma tall_mid : 0.104-0.35*z<h := by
  linarith only [d.strong_approx,d.midpoint,mul_nonneg d.cp.le
    (add_nonneg d.ga (sq_nonneg (1/2-H/2+z/4-j)))]

lemma large_cost : (j+(h+z))*(B/h) ≤ B+j*B/0.104+0.024*z/0.084 := by
  have he : B+0.35*j*B/0.104≤0.024 := by
    norm_num
    rcases le_or_gt j 0.35 with hj|hj
    · linarith only [d.second_width,mul_le_mul hj d.second_width.le d.gb (by norm_num)]
    linarith only [d.second_width,d.high_cost_bound,hj]
  have hw := mul_le_mul_of_nonneg_right he d.zp.le
  rw [←mul_div_assoc,div_le_iff₀ d.hp]
  norm_num at hw ⊢
  linarith only [hw,mul_le_mul_of_nonneg_right d.tall_mid.le (mul_nonneg d.jp.le d.gb),
    mul_le_mul_of_nonneg_right d.high.le d.zp.le]

lemma large_pay (hi:0.25≤ i-z) :
    (j+(h+z))*(B/h) < j*(2*(i-z)-j-0.07)+(h+z)*i := by
  have he := mul_le_mul (show 0.104+0.65*z≤h+z by linarith only [d.tall_mid])
    (show 0.25+z≤ i by linarith only [hi]) (by have := d.zp;positivity) d.cp.le
  have ht := d.large_margin
  have hu := d.large_cost
  norm_num at ht hu
  linarith only [he,ht,hu,sq_nonneg z,d.narrow,mul_le_mul_of_nonneg_left hi d.jp.le]

theorem large_caps (hi:0.25≤ i-z) (w:Shift z (i-z) j A B x m) :
    EndpointCaps z (h+z) (i-z) j A B x m h (z*(h+z)) := by
  obtain ⟨hx,hh⟩ := (d.first_window hi).limit w
  exact ⟨w,hx,hh,d.lambda_pos,
    by linarith only [d.large_pay hi,mul_lt_mul_of_pos_left hh d.jp],
    by linarith only [hh,d.high,hi,d.jcap],by linarith only [hh,hi]⟩

#print axioms large_caps
end Given
end Colouring.Continuum.Residual.Localize
