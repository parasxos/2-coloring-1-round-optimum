module

public import StrictLiftVoid

@[expose] public section


/-! W11–W18. The nominal values of the endpoint interactions. -/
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

open WeightedLayer (rise)
def HH (f:Rule) (r:I) (b:ℝ) :=
  let k:=1-(r:ℝ)
  let v:=1-q f
  let U:=q f*v-WeightedLayer.total f
  let p':=1-t f
  let W:=t f*p'-WeightedLayer.total (flipOuter f)
  k*(v+b)-v*b-b^2-v^2-WeightedLayer.total f+k+3-U-W-b*(p'-b)

def mix (f:Rule) (r:I) :=
  let k:=1-(r:ℝ)
  let v:=1-q f
  let p':=1-t f
  let U:=q f*v-WeightedLayer.total f
  let W:=t f*p'-WeightedLayer.total (flipOuter f)
  4*k+U+W+(r:ℝ)*(v+p')


end Colouring.Continuum.Residual.Arms.Lift
