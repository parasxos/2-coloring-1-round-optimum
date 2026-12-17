module

public import StrictOneFlatPins
public import StrictMatchingShell

@[expose] public section


/-! A12. Raw shell of the complemented rule above the smaller cut.
All integrals in this file use original, unscaled ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

def U (g : Rule) (v : T) := 1 - bits g v

def forward (g : Rule) (w : I) (v : Pair) :=
  ∫ z in Ioo (lowerCut (flipOuter g)) w, U g (v.1,v.2,z)

def backward (g : Rule) (w : I) (v : Pair) :=
  ∫ z in Ioo (lowerCut (flipOuter g)) w, U g (z,v.1,v.2)

def left (g : Rule) (w : I) (A O : Pair → ℝ) (x : I) :=
  (1-2*t g - col (lowerCut (flipOuter g)) w O x) *
    row (lowerCut (flipOuter g)) w A x -
  row (lowerCut (flipOuter g)) w (A * forward g w) x

def right (g : Rule) (w : I) (O B : Pair → ℝ) (y : I) :=
  (1-2*t g - row (lowerCut (flipOuter g)) w O y) *
    col (lowerCut (flipOuter g)) w B y -
  col (lowerCut (flipOuter g)) w (B * backward g w) y

def directed (g : Rule) (w : I) (A O B : Pair → ℝ) :=
  (1-2*t g) * (∫ x in Ioo (lowerCut (flipOuter g)) w, row (lowerCut (flipOuter g)) w O x) +
  (∫ x in Ioo (lowerCut (flipOuter g)) w, left g w A O x) +
  (∫ y in Ioo (lowerCut (flipOuter g)) w, right g w O B y)

def actual (g : Rule) (w : I) :=
  directed g w (fun v => U g (w,v.1,v.2)) (fun v => U g (v.1,w,v.2))
    (fun v => U g (v.1,v.2,w))

def trace (g : Rule) (l : I) :=
  directed g (σ l) (incomingTrace g l) (centralTrace g l) (outgoingTrace g l)

def baseline (f g : Rule) (w : I) :=
  (1-2*t g)*((w:ℝ)-t g)^2-((w:ℝ)-edge g)*((q g-t g)*((w:ℝ)-q g)-area f)

end Colouring.Continuum.Large
