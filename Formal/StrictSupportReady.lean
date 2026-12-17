module

public import StrictWideFinal
public import SharpSupportFinal
public import SharpSupportLow

@[expose] public section


/-! W04. The verified numerical support inequalities give the first phase without any hypotheses on the marks. -/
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
theorem border : Border g l := border_margins a b c (Mark.border_test a b c)

theorem separate {R:ℝ} (hf:Forward g h l R) (hb:Backward g h l R) : Separation g h l R :=
  separate_margins a b c (Mark.border_test a b c) hf hb

theorem first_phase : Phase g h l (height g l) := base_phase a b c (Mark.border_test a b c)

theorem bottom : Mark.Bottom g l := (border a b c).left.mono fun _ hy hx => (hy hx).le

theorem wide_phase (wide:Wide g l) : Phase g h l (height g l+Large.gap g) :=
  wide_phase_of a b c (Mark.border_test a b c) wide

#print axioms first_phase
#print axioms wide_phase


end Colouring.Continuum.Residual.Arms
