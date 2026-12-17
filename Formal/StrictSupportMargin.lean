module

public import StrictSupportSeparation
public import SharpSupportPrelude
public import SharpSupportScale

@[expose] public section


/-! W02. Low residual phase up to the exact height, given the five support margins. -/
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

abbrev Margins (g:Rule) (l:I) :=
  Support.Margins (u g) (Large.gap g) (height g l) (α g l) (β g l)

variable (d:Margins g l)
include a b c d
theorem border_margins : Border g l :=
  border_of a b c (Mark.small_payment a b c) d.1 d.2.1 d.2.2.1 d.2.2.2.1

theorem separate_margins {R:ℝ} (hf:Forward g h l R) (hb:Backward g h l R) : Separation g h l R :=
  separate_of a b c (border_margins a b c d) (Mark.small_payment a b c) d.2.2.2.2 hf hb

theorem base_phase : Phase g h l (height g l) :=
  ⟨border_margins a b c d,c.pos,le_add_of_nonneg_right (d_pos a c).le,next a b c,prev a b c,
    separate_margins a b c d (next a b c) (prev a b c)⟩

#print axioms base_phase


end Colouring.Continuum.Residual.Arms
