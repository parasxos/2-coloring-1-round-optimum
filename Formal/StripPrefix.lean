module

public import TreeSpikeReset

@[expose] public section


/-! A07 through A09. A pure prefix, described in original coordinates.
The depth l and widths b are lengths from the right, and the block
endpoints are original ranks. Only interior points need a block. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau

structure Blocks where
  lo : I → I
  hi : I → I

structure Uniform (p : Blocks) (l : I) (b : ℝ) : Prop where
  interior : ∀ᵐ i, σ l < i → σ l ≤ p.lo i ∧ p.lo i < i ∧ i < p.hi i ∧
    (p.hi i:ℝ)-(p.lo i:ℝ) = b
  same : ∀ᵐ i, σ l < i → ∀ᵐ j, p.lo i < j → j < p.hi i →
    p.lo j = p.lo i ∧ p.hi j = p.hi i
  last : ∃ v : I, (v:ℝ) = 1-(l:ℝ)+b ∧
    ∀ᵐ i, σ l < i → i < v → p.lo i = σ l ∧ p.hi i = v

def fixed (q : I) (l : I) (x y z : I) : Prop :=
  ¬ (q < x ∧ q < y ∧ (σ l < x ∨ σ l < y ∨ σ l < z))

structure Prefix (f g h : Rule) (l : I) (p : Blocks) : Prop extends SpikeReset f g h where
  blocks : Uniform p l (bCut f)
  size : bRank f ≤ l
  flat : l ≤ firstLow f
  cube : ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 → lowerCut g < v.2.2 →
    (σ l < v.1 ∨ σ l < v.2.1 ∨ σ l < v.2.2) →
    (h v ≠ true ↔ σ l < v.2.1 ∧ v.1 < p.hi v.2.1 ∧ v.2.2 < p.lo v.2.1)
  wing : ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 →
    lowerCut (flipOuter g) < v.2.2 → v.2.2 < lowerCut g →
    (σ l < v.1 ∨ σ l < v.2.1) →
    (h v = true ↔ σ l < v.1 ∧ v.2.1 < p.lo v.1)
  cross : ∀ᵐ v : T, σ l < v.1 → lowerCut (flipOuter g) < v.2.1 → v.2.1 < lowerCut g →
    lowerCut (flipOuter g) < v.2.2 → h v = true
  idle : ∀ᵐ v : T, fixed (lowerCut g) l v.1 v.2.1 v.2.2 ∨ v.2.2 < lowerCut (flipOuter g) →
    h v = g v

end Colouring.Continuum.Strip
