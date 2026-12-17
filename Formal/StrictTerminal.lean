module

public import SharpProjectionData

@[expose] public section


/-! P09. On a terminal class each of the three slots has the same
action as its one-sided endpoint limit almost everywhere. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

structure Terminal (f : Rule) (m : I) : Prop where
  sel : Selected f
  high : m < 1
  low : 1-(m:ℝ) ≤ t f
  bitL : ∀ᵐ p:T, m<p.1 → (f p = true ↔ p.2.1 < upperTrace (flipOuter f) p.2.2)
  bitR : ∀ᵐ p:T, m<p.2.2 → (f p = true ↔ p.2.1 < upperTrace f p.1)
  bitC : ∀ᵐ p:T, m<p.2.1 → (f p = true ↔ threshold f (p.1,p.2.2)=1)

end Colouring.Continuum
