module

public import SharpStripWindow

@[expose] public section


/-! A07. Traces at the residual upper endpoint, using original ranks.
The indicator traces describe missing values of the original rule. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau

structure Tail (g : Rule) (r : ℝ) (l : I) : Prop where
  clean : ∀ᵐ y:I, lowerCut g < y → y<σ l → ∀ᵐ z:I, q g+r<(z:ℝ) → z<σ l →
    ∃ w:I, w<σ l ∧ ∀ x:I, w<x → x<σ l → g (z,y,x)=true
  hole : ∃ j:I, lowerCut g < j ∧ j<σ l ∧ ∃ x:I, lowerCut g < x ∧ x<σ l ∧
    ∀ i:I, lowerCut g < i → i<σ l → g (x,i,j)=true

abbrev Pair := I × I

def incomingTrace (g : Rule) (l : I) : Pair → ℝ :=
  {p | inDeg g p ≤ l}.indicator 1
def centralTrace (g : Rule) (l : I) : Pair → ℝ :=
  {p | threshold g p < σ l}.indicator 1
def outgoingTrace (g : Rule) (l : I) : Pair → ℝ :=
  {p | outDeg g p ≤ l}.indicator 1

def row (x y : I) (O : Pair → ℝ) (i : I) := ∫ j in Ioo x y, O (i,j)
def col (x y : I) (O : Pair → ℝ) (j : I) := ∫ i in Ioo x y, O (i,j)
def fullRows (x y : I) (O : Pair → ℝ) := {i | i∈Ioo x y ∧ row x y O i = (y:ℝ)-x}
def fullCols (x y : I) (O : Pair → ℝ) := {j | j∈Ioo x y ∧ col x y O j = (y:ℝ)-x}
def missing (x y : I) (O : Pair → ℝ) := ∫ i in Ioo x y, ((y:ℝ)-x-row x y O i)

end Colouring.Continuum.Strip
