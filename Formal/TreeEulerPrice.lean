module

public import SharpCubicData

@[expose] public section


/-! R10. The normalized price uses only the exact binary comparison
and the actual number and length of the initial strips. -/
noncomputable section
namespace Colouring.Continuum.Residual.Euler

def exactPrice (N z h e : ℝ) :=
  let L := (N-1-z)/2-h
  let P := L*e*(z/2-e/3)
  let S := e*(z-e)
  4*Cubic.Q N z e-1/6+h^2/2+h^3/3+
    z*(N/4+3*h^2/2+h-1/4)+z^2*(N/4+2*h+1/2)+11*z^3/12-
    4*P-(1-z)*L*e/2-(h+(1+z)/2)*S

end Colouring.Continuum.Residual.Euler
