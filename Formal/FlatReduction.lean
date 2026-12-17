module

public import TreeSplitFinal
public import StripTrial

@[expose] public section


/-! A10. A positive reverse area is impossible at an endpoint.
A violation of the exact theorem must have an entirely flat smaller side. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Strip
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

theorem reverse_null : area (flipOuter f) = 0 := by
  rcases (a.active.proj.budgets a.active.sel).Bp.eq_or_lt with h|h
  · exact h.symm
  exact (Strip.impossible a h (Strip.step a h a.strict_b) a.spacing).elim

theorem first_flat : FlatLow f (lowerCut (flipOuter f)) := a.no_reverse a.reverse_null

#print axioms reverse_null
#print axioms first_flat
end Colouring.Continuum.Endpoint

namespace Colouring
open Continuum

theorem flat_counterexample (he : ¬ Exact) :
    ∃ (f g : Continuum.Rule) (e X s m : I), Endpoint f g e X s m ∧
      FlatLow f (lowerCut (flipOuter f)) := by
  obtain ⟨f,g,e,X,s,m,a⟩ := endpoint_counterexample he
  exact ⟨f,g,e,X,s,m,a,a.first_flat⟩

#print axioms flat_counterexample
end Colouring
