module

public import SharpJointPay
public import SharpJointEuler

@[expose] public section


/-! W16, original orientation. We use only the second inequality of
the corrected R3 estimate. The scalar conclusion can therefore charge
the entire baseline cost even when the HH correction is discarded. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Weighted
variable {k d H i j f c h z A B W ξ : ℝ}

def value (N z h e β q t b A₀ A B:ℝ) :=
  combinedCost q t β h z N (Cubic.Q N z e) (L N z h) e (e*(z-e)) (Z N z h e) b A B A₀ 0

def X (q j b A k:ℝ) := j+q-b-2*A/k
def Y (i c B z f:ℝ) := i+0.4*c-(B+z*c)/f

namespace Data
variable (a:Data k d z H i j f c h B W)
include a

lemma Ypos : 0<Y i c B z f := by
  have hf : 0<f := by linarith only [a.fl]
  have hc : 0.104 ≤ c := by linarith only [a.hl,a.ce,a.zp]
  exact sub_pos.mpr ((div_lt_iff₀ hf).mpr (by
    linarith only [a.bu,mul_le_mul a.zu a.cmax (by linarith only [hc]) (by norm_num),
      mul_le_mul a.il a.fl (by norm_num) (by linarith only [a.il]),
      mul_le_mul hc a.fl (by norm_num) (by linarith only [hc])]))

lemma displacement (ha:0≤A) (hh:ξ≤0.07)
    (hd:k*ξ ≤ B+((c+ξ+(B+z*c)/f)/j)*A) :
    (k+Y i c B z f)*ξ ≤ (1+(i+0.4*c)/k)*(B+((c+0.07+(B+z*c)/f)/j)*A) := by
  have hk:0<k := by linarith only [a.kp]
  have hc:0<c := by linarith only [a.hl,a.ce,a.zp]
  have hj:0<j := by linarith only [a.jl]
  have hp:0≤(B+z*c)/f := div_nonneg (add_nonneg a.bp (mul_nonneg a.zp hc.le))
    (by linarith only [a.fl])
  have hw:0≤1+Y i c B z f/k := by have := a.Ypos; positivity
  have hu : k+Y i c B z f = (1+Y i c B z f/k)*k := by field_simp
  rw [hu,mul_assoc]
  refine (mul_le_mul_of_nonneg_left hd hw).trans ?_
  have h₀ : 0≤B+((c+0.07+(B+z*c)/f)/j)*A := by have := a.bp;positivity
  refine (mul_le_mul_of_nonneg_left (show B+((c+ξ+(B+z*c)/f)/j)*A ≤
    B+((c+0.07+(B+z*c)/f)/j)*A by gcongr) hw).trans ?_
  exact mul_le_mul_of_nonneg_right (by unfold Y;gcongr;exact sub_le_self _ hp) h₀

set_option maxHeartbeats 600000 in
lemma total (ha:0≤A) (hh:ξ≤0.07)
    (hd:k*ξ ≤ B+((c+ξ+(B+z*c)/f)/j)*A) (ht:A+B≤0.013)
    (hs:k*(i*A+j*B)-A*B≤k*W) (hm:W+loss k d H z ≤ (P k-H)*(H+(1-k)/2)) :
    2.4*A+B+k*ξ+(1-k+h)*(i+0.4*c)-(1-k+h-ξ-2*A/k)*Y i c B z f <
      baseF k d H+z*(0.784+0.94*H-0.69*k-0.01*d)-1.9*z^2+
      1.44*(0.22*z+0.00029+6*c*(tilt H z j)^2+6*c*A) := by
  have he:=a.net ha ht hs hm
  have hd':=a.displacement ha hh hd
  have hc:0<c := by linarith only [a.hl,a.ce,a.zp]
  have hp:0≤(B+z*c)/f := div_nonneg (add_nonneg a.bp (mul_nonneg a.zp hc.le))
    (by linarith only [a.fl])
  have hw:=mul_nonneg (div_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤2) ha)
    (show 0≤k by linarith only [a.kp])) hp
  unfold amountA amountB at he
  unfold Y at hd' ⊢
  simp only [div_eq_mul_inv] at he hd' hw ⊢
  linarith only [he,hd',hw]

end Data
end Colouring.Continuum.Residual.Localize.Joint

namespace Colouring.Continuum.Residual.Localize.Given
open Colouring.Weighted Joint
variable {N z h e κ H i j A B b : ℝ} (a : Given N z h e κ H i j A B)
include a

lemma forward_baseline :
    baseF (1-i-j) (j+z-i) H + z*(0.784+0.94*H-0.69*(1-i-j)-0.01*(j+z-i))-1.9*z^2+
      1.44*(0.22*z+0.00029+6*(h+z)*(Joint.tilt H z j)^2+6*(h+z)*A) ≤
    (1-(1-i-j)+h)*(i+0.4*(h+z))-
    refCost (j+h+z) (i+h) h z N (Cubic.Q N z e) (Joint.L N z h) e (e*(z-e)) (Joint.Z N z h e) := by
  have he := baseline (K:=1-i-j) (D:=j+z-i) (q:=j+h+z) (t:=i+h) (N:=N)
    (Q:=Cubic.Q N z e) (L:=Joint.L N z h) (e:=e) (S:=e*(z-e)) (Z:=Joint.Z N z h e)
    a.midpoint (by rw [a.midpoint];ring) (by ring) (by unfold Joint.L;rw [a.midpoint];ring)
  linarith only [he,a.higher,a.refund,a.inputs.choose_spec.hi,mul_le_mul_of_nonneg_right a.Nlo.le a.zp.le]

set_option maxHeartbeats 600000 in
theorem forward_pay
    (hb : b<j) (hξ : b-(j+z-i)≤0.07)
    (hd : (1-i-j)*(b-(j+z-i))≤B+((i+h+(B+z*(h+z))/(i-z)+b-j)/j)*A) :
    0 < Joint.X (j+h+z) j b A (1-i-j) ∧ 0 < Joint.Y i (h+z) B z (i-z) ∧
    Joint.value N z h e (j+h+z) (j+h+z) (i+h) b A A B <
      Joint.X (j+h+z) j b A (1-i-j)*Joint.Y i (h+z) B z (i-z) := by
  have hx : 2*A/(1-i-j)<0.08 := (div_lt_iff₀ (by linarith only [a.kmin])).mpr
    (by linarith only [a.first_width,a.kmin])
  refine ⟨by unfold Joint.X;linarith only [hb,hx,a.beta_lower],a.joint_data.Ypos,?_⟩
  rw [show i+h+(B+z*(h+z))/(i-z)+b-j=h+z+(b-(j+z-i))+(B+z*(h+z))/(i-z) by ring] at hd
  have he:=a.joint_data.total a.ga hξ hd a.width_sum.le a.shell a.moving_center
  unfold Joint.value Joint.X
  rw [displacement_cost]
  linarith only [he,a.forward_baseline]

#print axioms forward_pay
end Colouring.Continuum.Residual.Localize.Given
