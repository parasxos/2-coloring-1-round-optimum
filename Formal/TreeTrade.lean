module

public import StrictTerminal

@[expose] public section


/-! Pair sections for deletion of matched masses at the two ends.
The first two arguments of each section always index endpoint types. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

def highRank (f : Rule) : I := ⟨upperCut f,upperCut_box f⟩

def endpointPair (f : Rule) (s m i j x : I) : Prop :=
  (i < s → j < s →
    (f (i,j,x) = true ↔ lowerCut f < x) ∧
    (f (x,i,j) = true ↔ lowerCut (flipOuter f) < x) ∧
    f (i,x,j) ≠ true) ∧
  (i < s → m < j →
    f (i,j,x) ≠ true ∧ f (x,i,j) = true ∧
    (f (i,x,j) = true ↔ x < lowerCut f)) ∧
  (m < i → j < s →
    f (i,j,x) = true ∧ f (x,i,j) ≠ true ∧
    (f (i,x,j) = true ↔ x < lowerCut (flipOuter f))) ∧
  (m < i → m < j →
    (f (i,j,x) = true ↔ highRank (flipOuter f) < x) ∧
    (f (x,i,j) = true ↔ highRank f < x) ∧
    f (i,x,j) = true)

def TradeTable (f : Rule) (s m : I) : Prop :=
  ∀ᵐ p : T, endpointPair f s m p.1 p.2.1 p.2.2

end Colouring.Continuum
