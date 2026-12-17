module

public import StrictTerminalCost

@[expose] public section


/-! P09. Terminal representative with the original upper traces
almost everywhere and both lower cuts exactly. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ProjectionEstimates
open Terminal
variable {f : Rule} {e X m : I}

private lemma trace_bound (ha : Alternating f) (hm : m < 1) (hu : upperCut f ≤ (m:ℝ))
    (hr : ∀ᵐ x, upperTrace (terminalRule f m) x = upperTrace f x) :
    (∀ x : I, upperTrace (terminalRule f m) x = min (upperTrace f x) m ∨
      upperTrace (terminalRule f m) x = upperTrace f x) ∧
    (∀ᵐ x : I, (x:ℝ) < upperCut f → upperTrace f x ≤ m) := by
  constructor
  · intro x
    rw [trace_term ha hm hu]
    unfold clampAt
    split
    · exact Or.inr (show upperTrace f x = 1 by assumption).symm
    exact Or.inl rfl
  filter_upwards [hr] with x hx
  intro hl
  rw [trace_term ha hm hu,clampAt,ite_eq_right (upper_before_cut ha hl).ne] at hx
  exact hx.symm.trans_le (min_le_right _ _)

theorem replace (h : ProjectionEstimates f e X m) :
    ∃ g : Rule, Terminal g m ∧ lowerCut g = lowerCut f ∧
      lowerCut (flipOuter g) = lowerCut (flipOuter f) ∧
      (∀ x : I, upperTrace g x = min (upperTrace f x) m ∨ upperTrace g x = upperTrace f x) ∧
      (∀ x : I, upperTrace (flipOuter g) x = min (upperTrace (flipOuter f) x) m ∨
        upperTrace (flipOuter g) x = upperTrace (flipOuter f) x) ∧
      (∀ᵐ x, upperTrace g x = upperTrace f x) ∧
      (∀ᵐ x, upperTrace (flipOuter g) x = upperTrace (flipOuter f) x) ∧
      (∀ᵐ x : I, (x:ℝ) < upperCut f → upperTrace f x ≤ m) ∧
      (∀ᵐ y : I, (y:ℝ) < upperCut (flipOuter f) → upperTrace (flipOuter f) y ≤ m) := by
  obtain ⟨hl,hr⟩ := Terminal.trace_eq h
  obtain ⟨l₁,l₂⟩ := trace_bound h.sel.alt h.high (left_cut h) hl
  refine ⟨terminalRule f m,terminal_ok h,lc_eq h,rc_eq h,l₁,?_,hl,hr,l₂,?_⟩
  · rw [← terminal_symm] at hr ⊢
    exact (trace_bound (flipOuter_alt h.sel.alt) h.high h.above hr).1
  rw [← terminal_symm] at hr
  exact (trace_bound (flipOuter_alt h.sel.alt) h.high h.above hr).2

#print axioms replace
end Colouring.Continuum.ProjectionEstimates
