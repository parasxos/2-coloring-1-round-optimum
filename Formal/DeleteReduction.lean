module

public import DeleteEqual

@[expose] public section


/-! Any remaining obstruction to the binary optimum must have strictly
unequal cuts, in every minimum-mean alternating representative. -/
open MeasureTheory
open scoped unitInterval
noncomputable section
namespace Colouring
open Continuum Continuum.ZPlateau Sharp

theorem binary_or_unequal {k : ℝ} (hk : BinaryMinimum gamma k) :
    completedIidOptimum (volume : Measure I) = binary gamma k ∨
    (completedIidOptimum (volume : Measure I) < binary gamma k ∧
      ∀ f : Continuum.Rule, Selected f → t f < q f) := by
  rcases (show completedIidOptimum (volume : Measure I) ≤ binary gamma k from
    (binary_deficit hk).2.1).eq_or_lt with he|hl
  · exact Or.inl he
  refine Or.inr ⟨hl,fun f h => lt_of_le_of_ne h.orient ?_⟩
  intro he
  exact hl.ne (h.equal_binary he hk).2.2.2

end Colouring
#print axioms Colouring.binary_or_unequal
