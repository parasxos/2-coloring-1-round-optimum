module

public import SharpChildVolume

@[expose] public section


/-! W10 and W13. The short original arm requires no interval
certificate. Four affine budget bounds and six overlapping price
comparisons suffice, with two displacement substitutions. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
namespace Given
variable (d:Given N z h e κ H i j A B)
include d

lemma short_volume (hi:i-z≤0.25) (hj:0.25≤j) (w:Shift z (i-z) j A B x m) :
    x<0.065 ∧ x+B/(K z (i-z) j-x)<0.065 := by
  have hh : 0.29<K z (i-z) j := by unfold K;linarith only [d.kmin]
  have hv := d.test_half hi hj w
  rcases le_total j 0.30 with hl|hl
  · have hk : 0.382≤K z (i-z) j := by unfold K;linarith only [hi,hl,d.narrow]
    exact volume_bound w d.fmin hi hh d.second_width hv
      (by linarith only [hk,hi]) (by linarith only [hk,hi])
      (d.weight hi 0.59 (by norm_num) (by linarith only [hj]) d.first_line_cap)
  exact volume_bound w d.fmin hi hh d.second_width hv
    (by linarith only [hh,hi]) (by linarith only [hh,hi])
    (d.weight hi 0.823 (by norm_num) (by linarith only [hl]) d.first_line_cap)

theorem slice_caps (hi:i-z≤0.25) (hj:0.25≤j) (w:Shift z (i-z) j A B x m) :
    EndpointCaps z (h+z) (i-z) j A B x m h (z*(h+z)) := by
  obtain ⟨hx,hh⟩ := d.short_volume hi hj w
  have hk : 0.29<K z (i-z) j := by unfold K;linarith only [d.kmin]
  obtain ⟨he,hp⟩ := volume_payment w hk hh
    (d.weight hi 0.534 (by norm_num) (by linarith only [hj]) d.second_line_cap)
  refine ⟨w,hx,by linarith only [hh],d.lambda_pos,?_,
    by linarith only [hp,d.low_line_cap hj],by linarith only [he]⟩
  have hm := mul_lt_mul_of_pos_left (hp.trans_lt (d.short_price hj)) d.jp
  rw [mul_left_comm j (0.12:ℝ),mul_left_comm j (0.12:ℝ),mul_add j (2*(i-z)-j),mul_div_cancel₀ _ d.jp.ne'] at hm
  linarith only [hm]

theorem forward_caps (w:Shift z (i-z) j A B x m) :
    EndpointCaps z (h+z) (i-z) j A B x m h (z*(h+z)) := by
  rcases le_total 0.25 (i-z) with hi|hi
  · exact d.large_caps hi w
  rcases le_total j 0.25 with hj|hj
  · exact d.tiny_caps hj w
  exact d.slice_caps hi hj w

#print axioms forward_caps
#print axioms reversed_caps
end Given
end Colouring.Continuum.Residual.Localize
