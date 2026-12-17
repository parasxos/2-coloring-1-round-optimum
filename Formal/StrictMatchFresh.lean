module

public import StrictMatchSource

@[expose] public section


/-! K07. The weighted prefix retains every guarded section of the original optimizer. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

structure Fresh (g h:Rule) (r l:I) (p:Blocks) : Prop where
  blocks : Uniform p l (WeightedLayer.plateauLength (flipOuter g))
  size : (l:ℝ) ≤ coreF g r
  meas : Measurable h
  guard : WeightedLayer.Guard g h
  value : WeightedLayer.value h r = WeightedLayer.value g r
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



end Colouring.Continuum.Residual.Arms.Step
