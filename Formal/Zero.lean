module

public import ZeroBands
public import Peaks
public import BinaryRoot

@[expose] public section


/-! A least mean optimum of the original unrestricted problem, oriented
by the two bottom cuts. This rule and the first contact rule need not coincide. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

structure Selected (f : Rule) : Prop where
  meas : Measurable f
  alt : Alternating f
  min : Minimal 0 f
  orient : lowerCut (flipOuter f) ≤ lowerCut f

theorem selected_exists : ∃ f : Rule, Selected f := by
  obtain ⟨f,hf,ha,h₁,h₂⟩ := selection 0
  rcases le_total (lowerCut (flipOuter f)) (lowerCut f) with h|h
  · exact ⟨f,hf,ha,⟨h₁,h₂⟩,h⟩
  exact ⟨flipOuter f,flipOuter_meas hf,flipOuter_alt ha,flipOuter_minimal hf ⟨h₁,h₂⟩,h⟩

def j (f : Rule) := 1-mean f-2*agreement volume f
def H (f : Rule) := mean f-2*agreement volume f

namespace Selected
variable {f : Rule} (a : Selected f)
include a

theorem score : agreement volume f = completedIidOptimum (volume : Measure I) := a.min.score a.meas

theorem best : Best 1 (event f) := minimal_best a.meas a.min

theorem response : ∀ᵐ p : T, f p = true ↔ incident f p < 1 := by
  simpa only [zero_div,sub_zero] using strict_response a.meas a.min

theorem extreme : bands f ∧ bands (flipOuter f) :=
  ⟨a.min.bands a.meas a.alt,(flipOuter_minimal a.meas a.min).bands
    (flipOuter_meas a.meas) (flipOuter_alt a.alt)⟩

theorem identity : j f+H f = Sharp.κ₀ := by
  unfold j H Sharp.κ₀
  rw [a.score]
  ring

theorem localization :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let u := 1-q-t
    0.07072 < t ∧ t ≤ q ∧ 0.07072 < u ∧ 0.01768 < j f ∧
    j f ≤ q*t*u ∧ 0 ≤ H f ∧ H f ≤ j f := by
  obtain ⟨_,ht,hu⟩ := a.min.cut_bounds a.meas a.alt
  exact ⟨ht,a.orient,hu,a.min.bottom_gain a.meas,a.min.cut_product a.meas a.alt,
    a.min.top_nonneg a.meas,by unfold j H; linarith [a.min.half a.meas]⟩

end Selected
end Colouring.Continuum
#print axioms Colouring.Continuum.selected_exists
#print axioms Colouring.Continuum.Selected.extreme
#print axioms Colouring.Continuum.Selected.localization
