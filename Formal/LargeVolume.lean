module

public import StrictOneFlatPins

@[expose] public section


/-! A12. Directed value in a real interval above the flat class.
The cutoffs and price refer to g even if a reset has been made. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

def piece (g h : Rule) (w : I) : Event :=
  (event h)ᶜ ∩ (Ioo (lowerCut (flipOuter g)) w ×ˢ Ioo (lowerCut (flipOuter g)) w ×ˢ
    Ioo (lowerCut (flipOuter g)) w)

def score (g h : Rule) (w : I) := (1-2*t g)*M (piece g h w)-J (piece g h w)

lemma piece_meas (hh : Measurable h) (g : Rule) (w : I) :
    MeasurableSet (piece g h w) :=
  (event_meas hh).compl.inter (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo))

end Colouring.Continuum.Large
