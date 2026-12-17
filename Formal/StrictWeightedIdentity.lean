module

public import StrictWeightedInside
public import StrictWeightedRect
public import StrictWeightedSquare

@[expose] public section


/-! W07. Exact deletion identity on the retained cube. -/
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
theorem smaller_value :
    value h (smaller g l) (price g)=
      unweighted g h l-(∫ x in initial g l,action g h l x)+
      cRank g l^2*(price g*(rows g l+cols g l)-rows g l*cols g l) := by
  have hh : Bounded (fun v => cutIn g h l v*price g) :=
    (prior_bd c.blocks.meas (H_meas ..)).mul (Bounded.const _)
  rw [restricted_value a b c d,rectangle (cell_bd c.blocks.meas g l),rectangle hh,
    cut_zero a b c d measurableSet_Ioo (Set.Subset.refl _),cut_zero a b c d (H_meas ..) (H_J ..),
    cut_total a b c d,action_int a b c d,square_total a b c d,cell_total c.blocks.meas]
  ring

#print axioms smaller_value


end Colouring.Continuum.Residual.Arms
