module

public import SharpChildReversedBound

@[expose] public section


/-! W13. The upper payment bound after reversing the orientation
comes from the original supporting planes, without exchanging A and B
inside the Euler inequality. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}

def credit (i j h H z e:ℝ) :=
  i*j*(1-2*H-i-j)-h*(h+z)-e*(z-e)
namespace Given
variable (d:Given N z h e κ H i j A B)
include d
lemma upper_credit :
    credit i j h H z e ≤ i*j*(1-2*H-i-j)-H^2+0.072*z^2 := by
  rw [credit,d.midpoint]
  linarith only [d.payment.1]

lemma lower_credit :
    (i-z-0.011/(1-i-j))*A+j*B≤credit i j h H z e := by
  have hk : 0<1-i-j := by linarith only [d.kmin]
  have he : 0.011/(1-i-j)*(1-i-j)=(0.011:ℝ) := div_mul_cancel₀ _ hk.ne'
  apply le_of_mul_le_mul_left _ hk
  unfold credit
  linarith only [d.shell,congrArg (fun t => A*t) he,mul_le_mul_of_nonneg_left d.second_width.le d.ga,
    mul_nonneg (mul_nonneg hk.le d.zp.le) d.ga]

lemma low_error (hd:0.07≤j-(i-z)) :
    (i-z)*(A+B)≤credit i j h H z e := by
  have hk : 0<1-i-j := by linarith only [d.kmin]
  apply le_of_mul_le_mul_left _ hk
  unfold credit
  have hs : 0.011 ≤ (j-(i-z))*(1-i-j) :=
    le_trans (by norm_num) (mul_le_mul hd d.kmin.le (by norm_num) (by linarith only [hd]))
  linarith only [d.shell,mul_le_mul_of_nonneg_right hs d.gb,
    mul_le_mul_of_nonneg_right d.first_width.le d.gb,mul_nonneg (mul_nonneg hk.le d.zp.le) d.ga]

lemma jcap : j<0.457 := by linarith only [d.lower,d.right_bound]
lemma icap : i-z<0.377 := by linarith only [d.lower,d.left.2]

lemma kw_floor : 0.0879<k z (i-z) j := by
  unfold k kw
  rcases le_total (i-z) j with h'|h'
  · rw [max_eq_right h']
    linarith only [d.right_bound,d.midpoint,d.coarse,d.zp]
  rw [max_eq_left h']
  linarith only [d.left.2,d.midpoint,d.coarse,d.zp]

lemma reversed_gap (w:Shift z j (i-z) B A x m) : j-(i-z)<0.07 := by
  by_contra! h'
  have hg : i-z≤j := by linarith only [h']
  have hu := d.forward hg
  have hk : k z j (i-z)=kw z j := by unfold k;rw [max_eq_left hg]
  have hs : K z j (i-z)=1-i-j := by unfold K;ring
  have he : K z j (i-z)=k z j (i-z)+(j-(i-z)) := by rw [hk];unfold kw K;ring
  have hw : Wrong j (i-z) (k z j (i-z)) (credit i j h H z e) :=
    ⟨by rw [hk];exact hu.lower,by rw [hk];exact hu.lower',d.fmin,d.jcap,h',
      by linarith only [d.difference_upper],
      mul_nonneg d.ip.le d.ga |>.trans d.shellA,
      by linarith only [d.upper_credit,d.low_plane,d.narrow],
      by linarith only [d.upper_credit,d.high_plane,d.narrow]⟩
  have hv : i-z≤0.18 ∨ 0.12≤j-(i-z) := by
    by_contra! h₀
    have hc : Window z j (i-z) B A :=
      ⟨d.narrow,by linarith only [h',h₀.1],h₀.1.le,by linarith only [d.icap],h₀.2.le,
        by rw [hs];exact d.kmin,hw.kp,d.second_width,d.first_width,
        by rw [add_comm];exact d.width_sum⟩
    exact h'.not_gt (hc.reversed w)
  have ht := hw.test hv
  rw [←he] at ht
  apply w.reversal (by linarith only [h'])
    (by rw [hk,mul_comm];linarith only [hu.minimum])
    (W:=credit i j h H z e) (by rw [hs,add_comm];exact d.lower_credit)
    (by rw [add_comm B];exact d.low_error h') ht
  rcases le_total (i-z) (K z j (i-z)) with hm|hm
  · apply lt_of_mul_lt_mul_left _ hu.fp.le
    linarith only [ht,mul_le_mul_of_nonneg_right hm hw.nn]
  have hi : 0.29< i-z := by linarith only [hm,hs,d.kmin]
  have hh : 0.36<j := by linarith only [hi,h']
  have h₀ := mul_le_mul (mul_le_mul hi.le hw.klo.le
    (by linarith only [d.jcap]) (by linarith only [hi])) h'
    (by norm_num) (mul_nonneg hu.fp.le w.kp.le)
  linarith only [h₀,hw.second,hh,d.jcap]

#print axioms reversed_gap
end Given
end Colouring.Continuum.Residual.Localize
