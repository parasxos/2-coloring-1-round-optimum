module

public import StrictHingeEuler
public import SharpSupportWide

@[expose] public section


/-! W05. Assembly of the full initial interval and the exact directed interface. -/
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

include a b c
theorem regime : Regime g h l :=
  let hv := wide_phase a b c (Mark.wide a b c)
  ⟨hv,levels a b c hv⟩

theorem exact_interface : Mark.interface g h l = Large.gap g*(height g l+Large.gap g)*
    (U g l+2*Large.gap g*β g l) := interface a b c (regime a b c)

#print axioms regime
#print axioms exact_interface


end Colouring.Continuum.Residual.Arms
