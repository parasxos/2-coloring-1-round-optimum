module

public import StrictWeightedRemove
public import TreeSwapBottom

@[expose] public section


/-! W07. Exact deletion of the residual initial class at the original parent score. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

variable (d:Regime g h l)
include a b c d
theorem deletion :
    unweighted g h l-cRank g l*(price g*Strip.L g l^2+u g*bCut f*(Large.gap g-bCut f)-
      Large.gap g*(U g l-height g l*β g l))+
      cRank g l^2*(price g*(rows g l+cols g l)-rows g l*cols g l) ≤ ((3+Sharp.κ₀)/8)*price g^4 :=
  deletion_of a b c d (bottom_action a b c d)

#print axioms deletion


end Colouring.Continuum.Residual.Arms
