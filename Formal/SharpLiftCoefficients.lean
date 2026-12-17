module

public import SharpLiftExpansion

@[expose] public section


/-! W12, W15 and W18. The class with both signs uses the old
spacing and the combined direction varies it by two fifths. -/
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift

set_option maxHeartbeats 600000 in
theorem quad_top (N u z a e β q t b A₀ A B Q r R:ℝ) (hL:0<slot N u z a) :
    cost N u z a e β (β*(a-β)-A₀) Q 0 0 r R+hits u z a q t b A B 0 =
      -topCost N u z a e q t b A Q := by
  rw [cost_eq _ _ _ _ _ _ _ _ _ _ _ _ hL]
  unfold hits topCost stripPart restPart
  dsimp only
  ring

set_option maxHeartbeats 1000000 in
theorem quad_joint (N u z a e β q t b A₀ A B Q r R:ℝ) (hL:0<slot N u z a) :
    cost N u z a e β (β*(a-β)-A₀) Q 1 (2/5) r R+hits u z a q t b A B 1 =
      -energy N u z a e β q t b A₀ A B Q-r*(z+(2/5)*(a-u+z))*R := by
  rw [cost_eq _ _ _ _ _ _ _ _ _ _ _ _ hL]
  unfold hits energy topCost stripPart restPart
  dsimp only
  ring

#print axioms quad_top
#print axioms quad_joint
end Colouring.Continuum.Residual.Arms.Lift
