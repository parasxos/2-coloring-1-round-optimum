module

public import Zero

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def overflow (f : Rule) :=
  ∫ i in Iio (lowerCut f), max ((upperTrace f i:ℝ) - (1 - (lowerCut (flipOuter f):ℝ))) 0

def tailMass (f : Rule) :=
  volume.real {i | i < lowerCut f ∧ 1-(lowerCut (flipOuter f):ℝ) < upperTrace f i}

end Colouring.Continuum
