module

public import SharpCubicData

@[expose] public section


/-! R11 and R12. Scalar Euler quantities, with lengths scaled by u.
The real s is the lower bound on the strip gain divided by z squared. -/
noncomputable section
namespace Colouring.Continuum.Residual.Euler

def row (z h s x y t u a:ℝ) : Prop := x≤z ∧ z≤y ∧ t≤h ∧ h≤u ∧ s=a

def Region (z h s:ℝ) : Prop :=
  row z h s 0.080 0.090 0.065 0.068 0.176 ∨
  row z h s 0.090 0.096 0.064 0.068 0.176 ∨
  row z h s 0.096 0.104 0.062 0.068 0.168 ∨
  row z h s 0.104 0.116 0.060 0.068 0.168 ∨
  row z h s 0.116 0.145 0.057 0.068 0.168 ∨
  row z h s 0.096 0.125 0.068 0.081 (105/676)

def C (z h s:ℝ) := h*(h+z)+s*z^2
def D (z h s i j:ℝ) := 2*h+z+C z h s/(i*j)-max (z*(1-i-j)-h*j) 0/(j+z)
def W (z h s i j:ℝ) := i*j*(1-2*h-z-i-j)-C z h s
def δ (z h j:ℝ) :=
  4*Cubic.Q₀-1/6+h^3/12-h/4+z*(h^2/4-h/8+39/160-5/16)+
    z^2*(3*h/16+39/160-1441/4000)+361*z^3/2400+(h+z)*(j-(1-h)/2)^2
def b (z h j:ℝ) := j+h+z
def F (z h j:ℝ) := j^2+(h+z)*(2*z-h)
def R (z h j:ℝ) :=
  max (max 0 (max ((h+z)*(1-z-j)-h*b z h j) ((h+z)*(1-z-j+2*z-b z h j))))
    (4*z*F z h j)

end Colouring.Continuum.Residual.Euler
