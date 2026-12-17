module

public import SharpMatchSmall
public import TreeStepFinal

@[expose] public section


/-! K05 and K09. The actual score over the upper interval is
expressed in the coordinates of the unit-rank residual throughout. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
variable {k:Rule} {r:I}

abbrev coreK (k:Rule) (r:I) := 1+(r:ℝ)-q k-t k
abbrev coreD (k:Rule) := q k-t k
abbrev coreF (k:Rule) (r:I) := t k-r

def prim (k:Rule) (r:I) (w:ℝ) :=
  let K:=coreK k r
  let D:=coreD k
  let A:=WeightedLayer.total k
  let edge:=1+(r:ℝ)-t k
  (K+D)*(w-t k)^3/3-D*(w-edge)^3/3-(D*K-A)*(w-edge)^2/2

def AtPrice (k:Rule) (r:I) (Y:ℝ) : Prop :=
  priceAt (rev k) (Ioo (endT k) 1) (1+(r:ℝ)-2*t k) ≤
    (3+Sharp.κ₀)/8*(coreK k r+coreD k)^4+
      prim k r 1-prim k r (1+(r:ℝ)-t k)+Y

def wide (k:Rule) (r:I) : Prop :=
  let K:=coreK k r
  let D:=coreD k
  let A:=WeightedLayer.total k
  AtPrice k r (coreF k r*K*D^2/4+K^2*Matching.C (D/K)*A)

def narrow (k:Rule) (r:I) (v:ℝ) : Prop :=
  let K:=coreK k r
  let D:=coreD k
  let A:=WeightedLayer.total k
  let F:=coreF k r
  AtPrice k r (v*3*K*D^2/16+(F-v)*K^3*Large.GH (D/K)+((F-v)*K+(F-v)^2/2)*A)

end Colouring.Continuum.Residual.Arms.Step
