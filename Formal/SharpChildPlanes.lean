module

public import SharpWeightedUpper

@[expose] public section


/-! W10. Two additional support planes for the original orientation.
These imply the lower cut separation without any interval tests. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

lemma kmin : 0.29<1-i-j := by
  let K := 1-i-j
  have hp : 2*H<K := by unfold K;linarith only [a.sum]
  by_contra! h'
  have hu : K≤0.29 := h'
  have hs : i*j≤(1-K)^2/4 := by unfold K;linarith only [sq_nonneg (i-j)]
  have he : (1-K)^2*(K-2*0.10395) ≤ (1-0.29)^2*(0.29-2*0.10395) := by
    have hh := sub_nonneg.mpr hu
    linarith only [hh,sq_nonneg (0.29-K),pow_nonneg hh 3]
  have hw := (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hp.le)).trans
    (mul_le_mul_of_nonneg_left (show K-2*H≤K-2*0.10395 by linarith only [a.coarse,a.zp])
      (show 0≤(1-K)^2/4 by positivity))
  unfold K at he hw
  linarith only [a.shape,he,hw,mul_le_mul_of_nonneg_right (a.coarse.le) a.pos.le,
    pow_le_pow_left₀ (by norm_num) (show 0.10395≤H by linarith only [a.coarse,a.zp]) 2,
    pow_le_pow_left₀ a.zp.le a.narrow.le 2]

lemma jmin : 0.225<j := by
  by_contra! h'
  have he := pow_le_pow_left₀ (show (0:ℝ)≤0.4367-0.225 by norm_num)
    (show 0.4367-0.225≤1/2-H/2+z/4-j by linarith only [a.capH,a.zp,h']) 2
  linarith only [a.approx,a.capH,a.zp,mul_le_mul (show H≤h+z by linarith only [a.midpoint,a.zp])
    he (sq_nonneg _) a.cp.le,mul_nonneg a.cp.le a.ga]

lemma low_plane :
    i*j*(1-2*H-i-j)-H^2+0.072*z^2 < 0.04842*(i-z)-0.00742+0.00635*z := by
  have he := plane (H:=H) (μ:=0) (s:=0.356) 0.115 0.22 a.ip a.jp (by norm_num) le_rfl
    (by linarith only [a.left.2,a.hp])
  have hw := a.cubic (p:=0.0020639) (u:=2.85) (l:=0.38664/0.162) (m:=0.345)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a.stronger
  norm_num at hw
  linarith only [he,hw,a.midpoint,mul_le_mul_of_nonneg_right a.narrow.le a.zp.le,
    a.zp,a.ip,a.narrow,a.high,a.left_bound]

lemma high_plane :
    i*j*(1-2*H-i-j)-H^2+0.072*z^2 < 0.01462-0.03307*j+0.00511*z := by
  have he := plane (H:=H) (μ:=0) (s:=0.245) 0.115 0.38 a.jp a.ip (by norm_num) le_rfl
    (by linarith only [a.right_bound,a.cp])
  have hw := a.cubic (p:=0.0020639) (u:=2.85) (l:=0.4162/0.100) (m:=0.554)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a.stronger
  norm_num at hw
  linarith only [he,hw,a.midpoint,mul_le_mul_of_nonneg_right a.narrow.le a.zp.le,
    a.zp,a.jp,a.narrow]

lemma fmin : 0.144< i-z := by
  linarith only [a.low_plane,a.shape,a.narrow]

lemma armCost (hd:0.1<j+z-i) (hh':0.106≤j+z-i ∨ i-z≤0.176) :
    i*(A+B) ≤ i*j*(1-2*H-i-j)-H^2+0.072*z^2 := by
  have hk : 0<1-i-j := by linarith only [a.kmin]
  have hh : A ≤ (j-i)*(1-i-j) := by
    rcases le_or_gt 0.106 (j+z-i) with h'|h'
    · exact a.first_width.le.trans ((show (0.011:ℝ)≤0.038*0.29 by norm_num).trans
        (mul_le_mul (by linarith only [h',a.narrow]) a.kmin.le (by norm_num)
        (by linarith only [h',a.narrow])))
    have hi := hh'.resolve_left h'.not_ge
    exact a.first_width.le.trans ((show (0.011:ℝ)≤0.032*0.474 by norm_num).trans
      (mul_le_mul (by linarith only [hd,a.narrow]) (by linarith only [hi,h',a.narrow]) (by norm_num)
        (by linarith only [hd,a.narrow])))
  have hw : H^2-h*(h+z)-e*(z-e) ≤ 0.072*z^2 := by
    rw [a.midpoint]
    linarith only [a.payment.1]
  apply le_of_mul_le_mul_left _ hk
  linarith only [a.shell,mul_le_mul_of_nonneg_right hh a.gb,mul_le_mul_of_nonneg_right hw hk.le]

lemma low_armCost (hd:0.1<j+z-i) (hi:i-z≤0.176) : A+B<0.00635 := by
  by_contra! h'
  linarith only [a.low_plane,a.armCost hd (.inr hi),mul_le_mul_of_nonneg_right h' a.ip.le,hi]

#print axioms low_armCost
#print axioms high_plane
#print axioms jmin
end Given
end Colouring.Continuum.Residual.Localize
