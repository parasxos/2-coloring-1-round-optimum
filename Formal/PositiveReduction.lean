module

public import Orientation
public import FinalReduction
public import SharpProjectionFinal
public import TreeProjection
public import StrictTerminalFinal
public import TreeActive
public import Initial

@[expose] public section


/-! Any failure of the unrestricted formula forces the positive
plateau geometry and a terminal representative with the same cuts. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring
open Continuum ZPlateau

theorem positive_counterexample (he : ¬ Exact) :
    ∃ (f : Continuum.Rule) (e X m : I), ProjectionEstimates f e X m := by
  obtain ⟨f,h,hd,hn⟩ := necessary_counterexample he
  obtain ⟨hu,hv⟩ := h.orientation hn hd
  obtain ⟨e,X,p⟩ := h.projections_of_orientation hn hd hu hv
  obtain ⟨m,hm⟩ := p.estimates h
  exact ⟨f,e,X,m,hm⟩

theorem active_counterexample (he : ¬ Exact) :
    ∃ (f g : Continuum.Rule) (e X m : I), ActiveProjection f e X m ∧ Terminal g m ∧
      lowerCut g = lowerCut f ∧ lowerCut (flipOuter g) = lowerCut (flipOuter f) ∧
      (∀ᵐ x, upperTrace g x = upperTrace f x) ∧
      (∀ᵐ x, upperTrace (flipOuter g) x = upperTrace (flipOuter f) x) := by
  obtain ⟨f,e,X,m,h⟩ := positive_counterexample he
  obtain ⟨g,hg,hq,ht,_,_,hr,hv,_,hc⟩ := h.replace
  exact ⟨f,g,e,X,m,⟨h,hc,h.active hg hq ht hr hv hc⟩,hg,hq,ht,hr,hv⟩

#print axioms active_counterexample
#print axioms positive_counterexample
end Colouring
