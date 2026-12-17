module

public import SharpBorder
public import Full
public import TreeContact
public import TreeDensity

@[expose] public section


/-! A choice of the *same* measurable maximizer for the subsequent contact arguments.
Reflection is a symmetry of the optimization problem. No symmetry of a rule is assumed. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

structure Onset (τ : ℝ) (f : Rule) : Prop where
  lower : 8/9 ≤ τ
  upper : τ < 0.91501
  prices : ∀ x : ℝ, 0 < x → (gainMax x = 8*gamma*x^4 ↔ x ≤ τ)
  meas : Measurable f
  alt : Alternating f
  contact : Sharp.Contact gamma τ (M (event f)) (J (event f))
  orient : lowerCut (flipOuter f) ≤ lowerCut f

theorem onset_exists : ∃ (τ : ℝ) (f : Rule), Onset τ f := by
  obtain ⟨τ,hl,hu,hm,f,hf,ha,hc⟩ := first_contact
  rcases le_total (lowerCut (flipOuter f)) (lowerCut f) with h|h
  · exact ⟨τ,f,hl,hu,hm,hf,ha,hc,h⟩
  refine ⟨τ,flipOuter f,hl,hu,hm,flipOuter_meas hf,flipOuter_alt ha,?_,h⟩
  change Sharp.Contact gamma τ (M (Tree.reverse (event f))) (J (Tree.reverse (event f)))
  obtain ⟨_,m,j⟩ := reverse_moments (event_meas hf)
  rwa [m,j]

namespace Onset
variable {τ : ℝ} {f : Rule} (a : Onset τ f)
include a

theorem pos : 0 < τ := by linarith [a.lower]
theorem lt : τ < 1 := by linarith [a.upper]

theorem best : Best τ (event f) := by
  intro g hg
  linarith only [a.contact.1, universal_support hg τ a.pos]

theorem response : ∀ᵐ p : T, f p = true ↔ incident f p < τ :=
  (contact_response a.meas a.pos a.contact).2.2.mono (fun _ h => h.2)

theorem no_ties : ∀ᵐ p : T, incident f p ≠ τ :=
  (contact_response a.meas a.pos a.contact).2.2.mono (fun _ h => h.1)

theorem lines : volume.real (fullRows f) < τ ∧ volume.real (fullCols f) < τ ∧
    1 < volume.real (fullRows f) + volume.real (fullCols f) :=
  full_lines a.meas a.alt a.pos a.lt a.prices a.contact

theorem cuts :
    volume.real (fullCols f) = 1 - (lowerCut f:ℝ) ∧
    volume.real (fullRows f) = 1 - (lowerCut (flipOuter f):ℝ) ∧
    1-τ < (lowerCut f:ℝ) ∧ 1-τ < (lowerCut (flipOuter f):ℝ) ∧
    (lowerCut f:ℝ) + (lowerCut (flipOuter f):ℝ) < 1 ∧
    (∀ x y : I, (x:ℝ) < 1-τ → y < lowerCut f → threshold f (x,y) = 0) ∧
    (∀ x y : I, x < lowerCut (flipOuter f) → (y:ℝ) < 1-τ → threshold f (x,y) = 0) :=
  contact_cuts a.alt a.response a.pos a.lt a.lines.1 a.lines.2.1 a.lines.2.2

end Onset
end Colouring.Continuum
#print axioms Colouring.Continuum.onset_exists
#print axioms Colouring.Continuum.Onset.cuts
