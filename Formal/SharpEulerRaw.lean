module

public import SharpEulerData

@[expose] public section


/-! R10. The common shell budget and column charges in the
original units, before division by the central length. -/
noncomputable section
namespace Colouring.Continuum.Residual.Euler

def rawW (u z h α β s:ℝ) := (α-h)*(β-h-z)*(u-α-β)-u*h*(h+z)-s*z^2*u
def rawK (u z h α β:ℝ) := u+h-α-(β-h-z)
def rawD (u z h α β s:ℝ) :=
  rawK u z h α β-rawW u z h α β s/((α-h)*(β-h-z))-
    max (z*rawK u z h α β-h*(β-h-z)) 0/(β-h)
def rawEll (z h β:ℝ) := min h ((h+z)*(1-max (h+z) (2*z)/β))
def rawCost (u z h α β E M:ℝ) :=
  max 0 ((h+z)*(u+h-β)-rawEll z h β*β)*M+
    z*max 0 (β-2*(h+z)+3*z*(h+z)/β)*E/(α-h)
def rawδ (u z h β:ℝ) := u^3 * δ (z/u) (h/u) ((β-h-z)/u)

end Colouring.Continuum.Residual.Euler
