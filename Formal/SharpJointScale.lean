module

public import SharpJointReverse
public import SharpJointTest

@[expose] public section


/-! W16. Scale the quadratic and the two discriminant factors from
the parent length to the original residual volume. -/
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open Colouring.Weighted Localize

set_option maxHeartbeats 1500000 in
theorem energy_scale (N u z h e β q t b A₀ A B:ℝ) (hu:0<u) :
    energy N u (u*z) (u*(1+h)) (u*e) (u*β) (u*q) (u*t) (u*b) (u^2*A₀) (u^2*A) (u^2*B)
      (Cubic.Q N z e) = u^2*Joint.value N z h e β q t b A₀ A B := by
  have hw : u*e*(2*(u*e)-u*z)/(2*slot N u (u*z) (u*(1+h)))=u*Joint.Z N z h e := by
    rw [show slot N u (u*z) (u*(1+h)) = u*Joint.L N z h by unfold slot Joint.L;ring,
      show 2*(u*e)-u*z=u*(2*e-z) by ring,show 2*(u*Joint.L N z h)=u*(2*Joint.L N z h) by ring,
      mul_assoc u e,mul_div_mul_left _ _ hu.ne']
    unfold Joint.Z
    ring
  unfold energy topCost Joint.value combinedCost
  dsimp only
  rw [hw]
  unfold slot Joint.L
  ring

#print axioms energy_scale
end Colouring.Continuum.Residual.Arms.Lift
