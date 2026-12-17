module

public import SharpContactCover
public import StrictCutFinal

@[expose] public section


/-! The exact optimum is now equivalent to binary optimality alone.
A single selected optimizer with null top suffices. -/
open MeasureTheory Distributed2Coloring
open scoped unitInterval
noncomputable section
namespace Colouring
open Continuum

theorem exact_iff_binary {k : ℝ} (hk : Sharp.BinaryMinimum gamma k) :
    Exact ↔ completedIidOptimum (volume : Measure I) = Sharp.binary gamma k := by
  refine ⟨fun h => ((exact_iff_gaps hk).mp h).1,fun hb => ?_⟩
  obtain ⟨τ,g,a⟩ := onset_exists
  obtain ⟨hd,_,_,hr,hu⟩ := contact_of_cover contactCover k hk hb τ g a
  exact (exact_iff_gaps hk).mpr ⟨hb,a.of_absorption hk hb hd hr hu⟩

theorem exact_of_split (h : SplitWitness) : Exact := exact_of_cover h contactCover

theorem exact_of_null {f : Continuum.Rule} (h : Selected f)
    (hn : volume {p | threshold f p = 1} = 0) : Exact :=
  exact_of_split ⟨f,h,h.null_equal hn⟩

theorem necessary_counterexample (he : ¬ Exact) :
    ∃ f : Continuum.Rule, Selected f ∧ ZPlateau.t f < ZPlateau.q f ∧
      volume {p | threshold f p = 1} ≠ 0 := by
  obtain ⟨f,h⟩ := selected_exists
  exact ⟨f,h,lt_of_le_of_ne h.orient (fun e => he (exact_of_split ⟨f,h,e⟩)),
    fun hn => he (exact_of_null h hn)⟩

theorem unrestricted_of_null {f : Continuum.Rule} (h : Selected f)
    (hn : volume {p | threshold f p = 1} = 0) {x k : ℝ} (p : Parameters x k) :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P k) ∧ IsLeast uniformScores (P k) :=
  unrestricted_of_cover ⟨f,h,h.null_equal hn⟩ contactCover p

#print axioms exact_iff_binary
#print axioms exact_of_split
#print axioms exact_of_null
#print axioms necessary_counterexample
#print axioms unrestricted_of_null
end Colouring
