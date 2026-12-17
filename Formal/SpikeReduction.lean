module

public import SharpSpikeFinal
public import StrictStripeFinal
public import TreeSpikeFinal
public import EndpointReduction

@[expose] public section


/-! A04 through A06. The two possible branches after the endpoint
reduction, including all restrictions required for the uniform strip test. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint
open ZPlateau Intermediate Removal
variable {f g : Rule} {e X s m w : I} {k j : ℝ} (a : Endpoint f g e X s m)

def obstruction (f g : Rule) : Prop :=
  0 < area (flipOuter f) ∧ 0.003 < q f-t f ∧ bCut f < 0.258*t f ∧
  ¬ SpikeFloor f g ∧
  ∀ l E : ℝ, 0 ≤ l → l ≤ 0.6*t f → 0 ≤ E → E ≤ vm f →
    (t f-l)*E ≤ area (flipOuter f) →
    (1-q f-l)*E+(q f-t f)*vm f < u f*(q f-t f)+area (flipOuter f)-area f

include a
theorem spike_or_flat : obstruction f g ∨ FlatLow f (lowerCut (flipOuter f)) := by
  rcases (a.active.proj.budgets a.active.sel).Bp.eq_or_lt with h|h
  · exact Or.inr (a.no_reverse h.symm)
  obtain ⟨k,hk,_⟩ := binary_root
  have hd := a.spike_gap_lower h
  exact Or.inl ⟨h,hd,a.spike_short h,a.spike_impossible h,
    fun _ _ => a.spike_decision hk hd⟩

#print axioms spike_or_flat
end Colouring.Continuum.Endpoint

namespace Colouring
open Continuum

theorem spike_counterexample (he : ¬ Exact) :
    ∃ (f g : Continuum.Rule) (e X s m : I), Endpoint f g e X s m ∧
      (Endpoint.obstruction f g ∨ FlatLow f (lowerCut (flipOuter f))) := by
  obtain ⟨f,g,e,X,s,m,a⟩ := endpoint_counterexample he
  exact ⟨f,g,e,X,s,m,a,a.spike_or_flat⟩
#print axioms spike_counterexample
end Colouring
