module

public import StrictMatchTop
public import TreeStripExtension

@[expose] public section


/-! K07. Describing the enlarged prefix prior to the width comparison. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

structure Bare (g h:Rule) (r l:I) (p:Blocks) : Prop where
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



structure Layer (g h : Rule) (r l β : I) : Prop where
  wider : l < β
  low : (β:ℝ) < coreF g r
  cube : ∀ᵐ p:T, p.1 ∈ Ioo (lowerCut g) (σ l) → p.2.1 ∈ Ioo (lowerCut g) (σ l) →
    p.2.2 ∈ Ioo (σ β) (σ l) → h p = true
  approach : ∀ᵐ j, j ∈ Ioo (lowerCut g) (σ β) → ∀ ε:ℝ, 0<ε →
    ∀ P : I → Prop, (∀ᵐ i, P i) →
    ∃ i∈Ioo (σ β) (σ l), P i ∧ N h i j < 1-(σ l:ℝ)+ε


variable {β : I}
lemma Bare.span (a:Source g r) (c:Bare g h r l p) : cEdge g r≤σ l := by
  change (cEdge g r:ℝ)≤1-(l:ℝ)
  rw [a.edge]
  have hm:=c.size
  unfold coreF at hm
  linarith only [hm]

lemma Bare.fresh (c:Bare g h r l p) (e:Uniform p l (WeightedLayer.plateauLength (flipOuter g))) :
    Fresh g h r l p :=
  ⟨e,c.size,c.meas,c.guard,c.value,c.cube,c.wing,c.cross,c.idle⟩

lemma Layer.gap (a:Source g r) (c:Layer g h r l β) : cEdge g r<σ β := by
  change (cEdge g r:ℝ)<1-(β:ℝ)
  rw [a.edge]
  have hm:=c.low
  unfold coreF at hm
  linarith only [hm]

#print axioms Layer.gap

end Colouring.Continuum.Residual.Arms.Step
