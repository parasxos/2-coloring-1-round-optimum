module

public import TreeExact

@[expose] public section


/-! Explicit witness in the original algorithm type. -/

open MeasureTheory Distributed2Coloring
open scoped unitInterval
noncomputable section
namespace Colouring.Tree

def paint : Bool → Fin 2 := fun c => if c then 1 else 0
private lemma paint_injective : Function.Injective paint := by decide

/-- Apply the tree rule to the three visible labels, using the two
colors of the original model. -/
def algorithm : ClassicalAlgorithm :=
  ⟨paint ∘ treeRule,(measurable_of_finite paint).comp treeRule_meas⟩

theorem algorithm_probability : algorithm.p = ENNReal.ofReal treeValue := by
  rw [←tree_probability,measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)]
  simp only [ClassicalAlgorithm.p,ClassicalAlgorithm.pEvent,algorithm,Function.comp_apply,
    paint_injective.eq_iff]
  rfl

/-- The displayed tree algorithm attains the infimum, and every
measurable one-round algorithm has at least its error probability. -/
theorem tree_optimal :
    algorithm.p = ClassicalAlgorithm.pStar ∧
    algorithm.p = ENNReal.ofReal (1/4-u*(1-u)^2/16) ∧
    ∀ a : ClassicalAlgorithm, algorithm.p ≤ a.p := by
  have he : algorithm.p = ClassicalAlgorithm.pStar := by
    rw [algorithm_probability,pStar_exact,treeValue_eq,P]
  exact ⟨he,algorithm_probability.trans (congrArg ENNReal.ofReal treeValue_eq),
    fun a=>he.trans_le (sInf_le (Set.mem_range_self a))⟩

#print axioms algorithm_probability
#print axioms tree_optimal
end Colouring.Tree
