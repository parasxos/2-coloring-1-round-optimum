module

public import StrictResidualFinal
public import StrictStripeFields

@[expose] public section


/-! R10. Mark the middle ranks and keep the original unnormalized coordinates. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Hessian
open Collapse (Bounded)

def inX (g h : Rule) (p : Pair) := ∫ z in Strip.band g, W h z p.1 p.2
def outX (g h : Rule) (p : Pair) := ∫ z in Strip.band g, W h p.1 p.2 z

structure Pins (g h : Rule) : Prop where
  low : ∀ᵐ p : Pair, p.1 < small g → p.2 < lowerCut g →
    N h p.1 p.2 = 1-t g ∧ D h p.1 p.2 = 1-q g ∧ inX g h p = Large.gap g ∧ outX g h p = 0
  above : ∀ᵐ p : Pair, p.1 < lowerCut g → lowerCut g < p.2 →
    N h p.1 p.2 = 1 ∧ D h p.1 p.2 = 0 ∧ inX g h p = Large.gap g ∧ outX g h p = 0
  below : ∀ᵐ p : Pair, small g < p.1 → p.2 < small g →
    N h p.1 p.2 = 0 ∧ inX g h p = 0
  through : ∀ᵐ p : Pair, small g < p.1 → p.2 ∈ Strip.band g →
    D h p.1 p.2 = 1-q g + outX g h p
  high : ∀ᵐ p : Pair, lowerCut g < p.1 → inX g h p = 0

end Colouring.Continuum.Residual.Mark
