module

public import StrictCutJoin
public import StrictReverseBudget
public import TreeCutFinal

@[expose] public section


/-!
E07 and P02. Exclude both common cut budgets. In particular every
selected optimizer with a null upper plateau has a common root and
achieves the exact unrestricted binary value.
-/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Intermediate

variable {f : Rule} {k : ℝ}

theorem Intermediate.Budget.impossible (a : Budget f k) : False := by
  obtain ⟨w,c⟩ := crossing a.sel
  exact (a.scalar c).impossible

theorem Selected.null_equal (h : Selected f) (hn : volume {p | threshold f p = 1} = 0) :
    t f = q f := by
  obtain ⟨k,hk,_⟩ := binary_root
  exact (qt h).2.1.eq_or_lt.resolve_right fun hd => (null_budget h hk hd hn).impossible

theorem Selected.null_binary (h : Selected f) (hn : volume {p | threshold f p = 1} = 0)
    (hk : Sharp.BinaryMinimum gamma k) :
    q f = (1-k)/2 ∧ H f = 0 ∧ (∀ᵐ p : T, BinaryAt f (lowerCut f) p) ∧
      completedIidOptimum (volume : Measure I) = Sharp.binary gamma k :=
  h.equal_binary (h.null_equal hn) hk

theorem Selected.no_reverse (h : Selected f)
    (hd : t f < q f) (hd' : q f-t f ≤ 0.052*t f)
    (ha : area f-overflow f ≤ 0.048*q f*u f) (ht : T₀ f ≤ 0.048*t f*u f)
    {l : ℝ} (hl : 0 < l) (hh : H f ≤ l*(W₀ f-l*(u f-T₀ f/t f))) : False := by
  obtain ⟨k,hk,_⟩ := binary_root
  exact (reverse_budget h hk hd hd' ha ht hl hh).impossible

#print axioms Selected.null_binary
#print axioms Selected.no_reverse
end Colouring.Continuum
