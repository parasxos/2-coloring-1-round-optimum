module

public import StrictResetPatch
public import StrictKernelIntegrals

@[expose] public section


/-! A09. Original-rank hypotheses that permit an exact ordered
replacement. None requires order of the modified parent. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Hessian

structure ResetData (g : Rule) (Y Z J : Set I) (r t : I) : Prop where
  meas : Measurable g
  opt : Optimal 0 g
  my : MeasurableSet Y
  mz : MeasurableSet Z
  sep : Disjoint Y Z
  edge : ∀ᵐ p:T, p.1 ∈ Y → p.2.1 ∈ Z → p.2.2 ∈ Y → (g p = true ↔ t < p.2.2)
  actions : ∀ᵐ p:I×I, p.1 ∈ Y → p.2 ∈ Z →
    (∀ᵐ x:I, (r<x → g (x,p.1,p.2) = true) ∧ (g (x,p.1,p.2) = true → r<x ∨ x∈J)) ∧
    (∀ᵐ z:I, g (p.1,p.2,z) = true → t<z)
  price : ∃ n : I → ℝ, ∀ᵐ i, i ∈ Y → ∀ᵐ x, x ∈ J → N g x i = n x
  out : ∀ᵐ j, j ∈ Z → ∀ᵐ z, t<z → D g j z ≤ (r:ℝ)
  approach : ∀ᵐ j, j ∈ Z → ∀ ε:ℝ, 0<ε → ∀ P : I → Prop, (∀ᵐ i, P i) →
    ∃ i∈Y, P i ∧ N g i j < 1-(r:ℝ)+ε

namespace ResetData

open PairStep

def rule (g : Rule) (Y Z : Set I) (r t : I) : Rule :=
  patch (Y ×ˢ Z) g (fun p => decide (r<p.1)) (fun p => decide (t<p.2.2))

end ResetData
end Colouring.Continuum
