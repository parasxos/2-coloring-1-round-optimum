module

public import PositiveReduction
public import TreeEndFinal
public import SharpKernelSquare

@[expose] public section


/-! Any failure of the unrestricted formula forces the simultaneous
endpoint inequalities. This reduction has no assumed structural input. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring
open Continuum ZPlateau

theorem endpoint_counterexample (he : ¬ Exact) :
    ∃ (f g : Continuum.Rule) (e X s m : I), Endpoint f g e X s m := by
  obtain ⟨f,e,X,m,a⟩ := positive_counterexample he
  obtain ⟨g,s,n,h⟩ := a.proj.endpoint a.sel
  exact ⟨f,g,e,X,s,n,h⟩

#print axioms endpoint_counterexample
end Colouring
