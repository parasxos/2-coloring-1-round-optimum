module

public import StrictLiftData

@[expose] public section


/-! W11–W18. The elementary polynomial and its quadratic part under the varying parent law. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

def base (N u z a e β U Q:ℝ) :=
  let h:=a-u
  let c:=h+z
  let L:=(N*u-u-z)/2-h
  u*L*e*(z/2-e/3)-u*a^3/3+z*u*a^2/2 + z*c*U+z^2*(c*β-h*a-(N+1)*u^2/8) -
    z^3*(h+5*u/12)-3*z^4/8-Q*u^4

def quad (P:ℝ→ℝ) := (16*(P 1+P (-1))-(P 2+P (-2))-30*P 0)/24

def cost (N u z a e β U Q τ μ r R:ℝ) :=
  let L:=(N*u-u-z)/2-(a-u)
  let dL:=-τ+(N-1)+N*μ/2
  quad fun x=>base N (u+(2+μ)*x) (z+μ*x) (a+(τ+2)*x) (e*(L+dL*x)/L)
    (β+(τ+1)*x) (U+(τ*(a-β)+a)*x+(τ+1)*x^2-r*x*R) Q

lemma quad_add (F G:ℝ→ℝ) : quad (fun x=>F x+G x)=quad F+quad G := by unfold quad;ring
lemma quad_sub (F G:ℝ→ℝ) : quad (fun x=>F x-G x)=quad F-quad G := by unfold quad;ring
lemma quad_four (a b c d e:ℝ) :
    quad (fun x=>a+x*b+x^2*c+x^3*d+x^4*e)=c := by unfold quad;ring
#print axioms quad_four

end Colouring.Continuum.Residual.Arms.Lift
