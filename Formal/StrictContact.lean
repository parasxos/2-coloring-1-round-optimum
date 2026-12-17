module

public import StrictWeak
public import Contact

@[expose] public section


/-!
M03 at every positive point of quartic contact.
-/
open MeasureTheory
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

theorem contact_response {f : Rule} {τ : ℝ} (hf : Measurable f) (ht : 0 < τ)
    (hc : Sharp.Contact gamma τ (M (event f)) (J (event f))) :
    Optimal (2-2*τ) f ∧ FixedMean (2-2*τ) f ∧
    ∀ᵐ x : T, incident f x ≠ τ ∧ (f x = true ↔ incident f x < τ) := by
  have formula {g : Rule} (hg : Measurable g) :
      tilt (2-2*τ) (point g) = τ/3 - 2*(τ*(M (event g)-1/3)-J (event g)) := by
    simp only [point,tilt,agreement_event hg]
    change 1 - 2*M (event g) + 2*J (event g) + (2-2*τ)*(M (event g)-1/2) = _
    ring
  have opt : Optimal (2-2*τ) f := by
    intro g hg
    rw [formula hf, formula hg, hc.1]
    linarith only [universal_support (event_meas hg) τ ht]
  have fix : FixedMean (2-2*τ) f := by
    intro g hg e
    rw [formula hg,formula hf,hc.1] at e
    have hc' : Sharp.Contact gamma τ (M (event g)) (J (event g)) :=
      ⟨by linarith only [e],universal_support (event_meas hg)⟩
    exact (hc.moments ht).1.trans (hc'.moments ht).1.symm
  refine ⟨opt,fix,?_⟩
  have nt := no_ties hf opt fix
  have resp := weak_response hf opt
  rw [show 1-(2-2*τ)/2 = τ by ring] at nt resp
  filter_upwards [nt,resp] with x hn hr
  refine ⟨hn,fun h => lt_of_le_of_ne (hr.1 h) hn,?_⟩
  intro h
  cases e : f x with
  | false => exact (not_lt.mpr (hr.2 e) h).elim
  | true => rfl

theorem first_contact_response :
    ∃ τ : ℝ, 8/9 ≤ τ ∧ τ < 0.91501 ∧
      (∀ x : ℝ, 0 < x → (gainMax x = 8*gamma*x^4 ↔ x ≤ τ)) ∧
      ∃ f : Rule, Measurable f ∧ Alternating f ∧
        Sharp.Contact gamma τ (M (event f)) (J (event f)) ∧
        Optimal (2-2*τ) f ∧ FixedMean (2-2*τ) f ∧
        ∀ᵐ x : T, incident f x ≠ τ ∧ (f x = true ↔ incident f x < τ) := by
  obtain ⟨τ,hl,hr,s,f,hf,ha,hc⟩ := first_contact
  exact ⟨τ,hl,hr,s,f,hf,ha,hc,contact_response hf (by linarith) hc⟩

#print axioms contact_response
#print axioms first_contact_response
end Colouring.Continuum
