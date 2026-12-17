module

public import TreeSpikeData

@[expose] public section


/-! A09. A reset preserves the two incident sections of the tested
ordered pairs and the input to the omitted-cost comparison. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

structure SpikeReset (f g h : Rule) : Prop where
  meas : Measurable h
  opt : Optimal 0 h
  out : ∀ᵐ p:T, lowerCut (flipOuter g) < p.1 → p.1 < lowerCut g → lowerCut g < p.2.1 → h p = g p
  inc : ∀ᵐ p:T, lowerCut (flipOuter g) < p.2.1 → p.2.1 < lowerCut g → lowerCut g < p.2.2 → h p = g p
  low : ∀ᵐ p:T, p.1 < firstLow f → p.2.2 < lowerCut g → h p = g p

def SpikeTriangle (g h : Rule) (l : ℝ) :=
  ∀ᵐ p:T, q g+0.008 < (p.1:ℝ) → lowerCut g < p.2.1 → p.2.1 < p.2.2 →
    1-l < (p.2.2:ℝ) → h p = true

end Colouring.Continuum
