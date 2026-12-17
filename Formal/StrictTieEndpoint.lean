module

public import StrictTie

@[expose] public section

/-!
M05. For a monotone rule at price one the two binary bits in the external
rank are nondecreasing. Their sum on a tie equals one a.e., so each is
a.e. constant.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

variable {f : Rule} {τ : ℝ}

private theorem bit_mono : Monotone bit := by
  intro a b hab
  cases a <;> cases b <;> norm_num [bit] at *
  exact (by decide : ¬ true ≤ false) hab

private theorem mono_tied (ha : Alternating f) {x : T} {l m : I}
    (hl : bit (prior f x l)+bit (after f x l) = 1)
    (hm : bit (prior f x m)+bit (after f x m) = 1) :
    prior f x l = prior f x m := by
  have e (a b : I) (h : a ≤ b) :
      bit (prior f x a) ≤ bit (prior f x b) ∧ bit (after f x a) ≤ bit (after f x b) :=
    ⟨bit_mono (ha h le_rfl le_rfl),bit_mono (ha le_rfl le_rfl h)⟩
  have eq : bit (prior f x l) = bit (prior f x m) := by
    rcases le_total l m with h|h
    · linarith [(e l m h).1,(e l m h).2]
    · linarith [(e m l h).1,(e m l h).2]
  cases el : prior f x l <;> cases em : prior f x m <;> simp [el,em,bit] at eq ⊢

theorem endpoint_ties (hf : Measurable f) (ha : Alternating f) (opt : Best 1 (event f)) :
    ∀ᵐ x : T, incident f x = 1 →
      ((mass (prior f x):ℝ) = 1 ∧ (mass (after f x):ℝ) = 0) ∨
      ((mass (prior f x):ℝ) = 0 ∧ (mass (after f x):ℝ) = 1) := by
  filter_upwards [tie_identity hf opt] with x hx
  intro eq
  have e := hx eq
  obtain ⟨l,hl⟩ := e.exists
  have mass_eq : (mass (prior f x):ℝ) = bit (prior f x l) := by
    have hu : Measurable (prior f x) := (meas_prior hf).comp (measurable_const.prodMk measurable_id)
    have h : (mass (prior f x):ℝ) = ∫ m, bit (prior f x m) := by
      change volume.real {l | prior f x l = true} = _
      simpa [bit,Set.indicator] using (integral_indicator_one (μ:=volume)
        (show MeasurableSet {m | prior f x m = true} from measurableSet_eq_fun hu measurable_const)).symm
    rw [h]
    have same : (fun m => bit (prior f x m)) =ᵐ[volume] fun _ => bit (prior f x l) :=
      e.mono (fun _ hm => congrArg bit (mono_tied ha hm hl))
    rw [integral_congr_ae same,integral_const,probReal_univ,one_smul]
  unfold incident at eq
  unfold bit at mass_eq
  split at mass_eq
  · left; exact ⟨mass_eq,by linarith⟩
  · right; exact ⟨mass_eq,by linarith⟩

/-- At every interior price all optimizers obey the strict local test. -/
theorem interior_response (hf : Measurable f) (opt : Best τ (event f))
    (hτ : 0 < τ) (hτ' : τ < 1) :
    ∀ᵐ x : T, incident f x ≠ τ ∧ (f x = true ↔ incident f x < τ) := by
  have h : Optimal (2-2*τ) f := by
    intro g hg
    simp only [point,tilt,agreement_event hf,agreement_event hg]
    have e : τ*mean g-J (event g) ≤ τ*mean f-J (event f) := opt _ (event_meas hg)
    linarith only [e]
  have w := weak_response hf h
  rw [show 1-(2-2*τ)/2 = τ by ring] at w
  filter_upwards [interior_no_ties hf opt hτ hτ',w] with x hn hw
  refine ⟨hn,fun h => lt_of_le_of_ne (hw.1 h) hn,?_⟩
  intro u
  cases b : f x
  · exact (not_lt.mpr (hw.2 b) u).elim
  · rfl

#print axioms endpoint_ties
#print axioms interior_response
end Colouring.Continuum
