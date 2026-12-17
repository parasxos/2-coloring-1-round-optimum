module

public import SharpChildQuarterTest

@[expose] public section


/-! W13. The small second arm gives both orientations of the
endpoint substitutions. The two width payments stay in their
original order in the Euler estimates. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
namespace Given
variable (d:Given N z h e κ H i j A B)
include d

lemma tiny_room (hj:j≤0.25) :
    0.387≤K z (i-z) j ∧ 0.342≤k z (i-z) j := by
  unfold K k kw
  have he := d.quarter_small hj
  constructor
  · linarith only [he,hj,d.difference_lower]
  rcases le_total (i-z) j with h'|h'
  · rw [max_eq_right h'];linarith only [he,hj]
  rw [max_eq_left h'];linarith only [he,hj,d.difference_lower]

lemma tiny_left (hj:j≤0.25) : Tiny z (i-z) j A B := by
  obtain ⟨hb,hh⟩ := d.quarter_widths hj
  have hi := d.quarter_arm hj
  have he := d.difference_lower
  refine ⟨hi.le,by linarith only [he,hj],by linarith only [d.jmin],by linarith only [he],
    by linarith only [hj,hi],(d.tiny_room hj).1,(d.tiny_room hj).2,?_,hb,?_,?_,?_⟩
  all_goals norm_num; linarith only [d.ga,d.gb,hh,hi]

lemma tiny_right (hj:j≤0.25) (w:Shift z j (i-z) B A x m) :
    Tiny z j (i-z) B A := by
  obtain ⟨hb,hh⟩ := d.quarter_widths hj
  have hi := d.quarter_arm hj
  have he := d.difference_lower
  refine ⟨by linarith only [d.jmin],by linarith only [hj],hi.le,
    (d.reversed_gap w).le,by linarith only [he],?_,?_,hb,?_,?_,?_,?_⟩
  · unfold K;linarith only [d.quarter_small hj,hj,he]
  · rw [k,max_comm];exact (d.tiny_room hj).2
  all_goals norm_num; linarith only [d.ga,d.gb,hh,d.jmin]

lemma first_window (hi:0.25≤ i-z) : Window z (i-z) j A B := by
  exact ⟨d.narrow,hi,by linarith only [d.jmin],d.jcap.le,by linarith only [d.difference_lower],
    by unfold K;linarith only [d.kmin],d.kw_floor,d.first_width,d.second_width,d.width_sum⟩

lemma second_window (hj:0.25≤j) (w:Shift z j (i-z) B A x m) :
    Window z j (i-z) B A := by
  have he := d.reversed_gap w
  exact ⟨d.narrow,hj,by linarith only [hj,he],by linarith only [d.icap],by linarith only [he],
    by unfold K;linarith only [d.kmin],by rw [k,max_comm];exact d.kw_floor,
    d.second_width,d.first_width,by rw [add_comm];exact d.width_sum⟩

lemma lambda_pos : 0< i-z-B/h := by
  have hh := div_le_div_of_nonneg_left d.gb (by norm_num : (0:ℝ)<0.084) d.high.le
  norm_num at hh
  linarith only [hh,d.fmin,d.second_width]

theorem tiny_caps (hj:j≤0.25) (w:Shift z (i-z) j A B x m) :
    EndpointCaps z (h+z) (i-z) j A B x m h (z*(h+z)) := by
  obtain ⟨hx,hx',hx''⟩ := (d.tiny_left hj).limit w
  have hl := d.quarter_arm hj
  refine ⟨w,hx,hx',d.lambda_pos,?_,by linarith only [hx',hj,hl,d.high],by linarith only [hx'']⟩
  have hz := d.quarter_small hj
  have he := d.height_quarter hj
  have hs : h>0.1143 := by linarith only [he,d.ga,hz,d.midpoint]
  have hu : j+(h+z)<0.3891 := by linarith only [hj,d.capH,d.midpoint,hz]
  have ht := div_le_div_of_nonneg_left d.gb (by norm_num : (0:ℝ)<0.1143) hs.le
  have hb := mul_le_mul hu.le ht (div_nonneg d.gb d.hp.le) (by norm_num)
  norm_num at hb
  have hc : 0.1208*0.17≤(h+z)*i := mul_le_mul
    (by linarith only [he,d.midpoint,d.ga,d.zp]) (by linarith only [hl,d.zp]) (by norm_num) d.cp.le
  have hm : 0.225*0.02≤j*(2*(i-z)-j-0.07) :=
    mul_le_mul d.jmin.le (by linarith only [hj,hl]) (by norm_num) d.jp.le
  linarith only [hc,hm,hb,(d.quarter_widths hj).1,mul_lt_mul_of_pos_left hx' d.jp]

#print axioms tiny_caps
#print axioms second_window
end Given
end Colouring.Continuum.Residual.Localize
