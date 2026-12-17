module

public import SharpWeightedBounds
public import TreeSwapBottom

@[expose] public section


/-! R13 and W08. The comparison and both deletion and exchange
bounds at any stopping prefix of the optimizing parent. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem exchange :
    let D:=parent f g h l
    D.exchangeLength-2*D.exchangeGap≤0 := by
  dsimp only
  rw [Weighted.Parent.exchange]
  exact neg_nonpos.mpr (slack a b c (guest_trial a b c (regime a b c)))

theorem parameters : Parameters f g l :=
  parameters_of a b c (bottom_action a b c (regime a b c)) (guest_trial a b c (regime a b c))

theorem bounds : Bounds g l := Parameters.bounds_of (upos a.term.sel) (parameters a b c)

#print axioms exchange
#print axioms parameters
#print axioms bounds
end Colouring.Continuum.Residual.Arms.Swap
