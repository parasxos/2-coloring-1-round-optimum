module

public import TreeTerminalEdge

@[expose] public section


open MeasureTheory
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def KI (f : Rule) :=
  (∫ x, (lowerTrace f x:ℝ))+(∫ x, (lowerTrace (flipOuter f) x:ℝ))

def KH (f : Rule) :=
  (∫ x, (upperTrace f x:ℝ))+(∫ x, (upperTrace (flipOuter f) x:ℝ))

end Colouring.Continuum
