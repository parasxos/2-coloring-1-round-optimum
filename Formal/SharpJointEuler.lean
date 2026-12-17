module

public import SharpJointData

@[expose] public section


/-! W16. The retained Euler expense pays for part of the unweighted
area in either orientation, always using the original A. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Weighted

def L (N z h:ℝ) := (N-1-z)/2-h
def Z (N z h e:ℝ) := e*(2*e-z)/(2*L N z h)

end Colouring.Continuum.Residual.Localize.Joint

namespace Colouring.Continuum.Residual.Localize.Given
open Joint Colouring.Weighted
variable {N z h e κ H i j A B : ℝ} (a : Given N z h e κ H i j A B)
include a

set_option maxHeartbeats 600000 in
lemma refund :
    0.22*z+0.00029+6*(h+z)*(Joint.tilt H z j)^2+6*(h+z)*A ≤ 1.5*H-(24*Cubic.Q N z e-1) := by
  have hp := a.price
  unfold Euler.exactPrice at hp
  have hs := a.spacing
  rw [abs_mul,abs_of_pos (show 0<(N-1-z)/2-h by linarith only [a.span])] at hs
  unfold Joint.tilt
  rw [show (1:ℝ)/2=0.5 by norm_num]
  apply retained (j:=j) (q:=j+h+z) a.high.le a.cap a.zp.le a.narrow.le a.Nlo.le
    (by linarith only [a.span]) hs a.midpoint rfl (by ring)
  linarith only [hp]

lemma paid :
    0.735*z ≤ e ∧ e ≤ 0.765*z := by
  obtain ⟨hl,hu⟩:=abs_le.mp a.pin
  constructor <;> linarith only [a.zp,hl,hu,mul_le_mul_of_nonneg_right a.narrow.le a.zp.le]

lemma Z_bound :
    Z N z h e ≤ 0.1535*z^2 := by
  have hl : 1.323 < Joint.L N z h := by unfold Joint.L;linarith only [a.span]
  have hw : e*(2*e-z) ≤ (0.765*z)*(0.53*z) := by
    exact mul_le_mul a.paid.2 (by linarith only [a.paid.2])
      (by linarith only [a.paid.1,a.zp]) (by linarith only [a.zp])
  exact (div_le_iff₀ (by linarith only [hl] : 0<2*Joint.L N z h)).mpr
    (by linarith only [hw,mul_le_mul_of_nonneg_right hl.le (sq_nonneg z),sq_nonneg z])

lemma Z_cost :
    (1.2*N-2)^2*Z N z h e ≤ (1.2*3.94-2)^2*(0.1535*z^2) := by
  apply mul_le_mul_of_nonneg_left a.Z_bound (sq_nonneg _) |>.trans
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [a.Nlo])
    (by linarith only [a.inputs.choose_spec.hi]) 2) (by positivity)

lemma higher :
    -1.9*z^2 ≤ (0.41-0.18*N)*z^2+(0.72*N-0.48*H-1.04)*(e-0.75*z)+
      (2.88*N-4.8)*(e*(z-e)-0.1875*z^2)-(1.2*N-2)^2*Z N z h e := by
  have hn := a.inputs.choose_spec.hi
  have hv:=abs_le.mp a.pin
  have he:=a.payment.1
  have hm := mul_le_mul_of_nonneg_left hv.1 (show 0≤0.72*N-0.48*H-1.04 by
    linarith only [a.Nlo,a.capH])
  have hc := mul_le_mul_of_nonneg_left he (show 0≤2.88*N-4.8 by linarith only [a.Nlo])
  linarith only [hm,hc,a.Z_cost,mul_le_mul_of_nonneg_right hn (sq_nonneg z),
    mul_le_mul_of_nonneg_right (show 0.10395≤H by linarith only [a.coarse,a.zp]) (sq_nonneg z),
    sq_nonneg z]

#print axioms higher
#print axioms refund
end Colouring.Continuum.Residual.Localize.Given
