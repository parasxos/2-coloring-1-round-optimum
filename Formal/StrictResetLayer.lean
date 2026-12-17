module

public import StripPrefix
public import StrictResetData

@[expose] public section


/-! A09. A layer in original rank coordinates, with the incoming
limit on columns below the layer specified by its essential infimum. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

structure Layer (f g h : Rule) (l β : I) : Prop where
  wider : l < β
  low : β < firstLow f
  cube : ∀ᵐ p:T, p.1 ∈ Ioo (lowerCut g) (σ l) → p.2.1 ∈ Ioo (lowerCut g) (σ l) →
    p.2.2 ∈ Ioo (σ β) (σ l) → h p = true
  approach : ∀ᵐ j, j ∈ Ioo (lowerCut g) (σ β) → ∀ ε:ℝ, 0<ε →
    ∀ P : I → Prop, (∀ᵐ i, P i) →
    ∃ i∈Ioo (σ β) (σ l), P i ∧ N h i j < 1-(σ l:ℝ)+ε

end Colouring.Continuum.Strip
