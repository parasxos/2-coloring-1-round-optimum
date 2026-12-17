module

public import SharpMatchIntro
public import TreeStepFinal
public import StrictLiftShort

@[expose] public section


/-! W17. The positive terminal class must be strictly shorter
than the first residual cut above its initial interval. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem no_large_b (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hs:Lift.State (residual g l) r)
    (v:forwardCaps g l) (d:Ready (residual g l) r) (hx:Lift.ShortFlat (residual g l) r) :
    plateauLength (flipOuter (residual g l))<t (residual g l)-r :=
  no_large_b_of a b c hp hr v hx (step_bound a b c hp hr hs d)

#print axioms no_large_b
end Colouring.Continuum.Residual.Arms.Swap
