module

public import SharpSign

@[expose] public section


/-!
C00. A product using either exterior rank in the first interval vanishes.
The spectator identities have been proved directly in SharpInversion.
They apply in both time orientations without separating the two cuts.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ}

theorem first_product_zero (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ p : T, ∀ x : I, (x:ℝ) < 1-τ → f (x,p.1,p.2.1) = true → f p ≠ true := by
  filter_upwards [hr] with p hp
  intro x hx h1 h2
  have hs : Ioi x ⊆ {v | prior f p v = true} :=
    fun _ hv => Bool.le_iff_imp.mp (ha (le_of_lt hv) le_rfl le_rfl) h1
  have hh := measureReal_mono (μ := volume) hs
  rw [measureReal_def volume (Ioi x),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)] at hh
  have hh' : 1 - (x:ℝ) ≤ (mass (prior f p) : ℝ) := hh
  have he := hp.mp h2
  unfold incident at he
  linarith [(mass (after f p)).2.1]

theorem last_product_zero (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ p : T, ∀ x : I, (x:ℝ) < 1-τ → f (p.2.1,p.2.2,x) = true → f p ≠ true := by
  filter_upwards [reverse_outer.quasiMeasurePreserving.tendsto_ae.eventually
    (first_product_zero (flipOuter_alt ha) (flipOuter_response hr))] with p hp
  exact hp

theorem exterior_product_zero (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ x : Q, ((x 0:ℝ) < 1-τ ∨ (x 3:ℝ) < 1-τ) →
      ¬ (f (x 0,x 1,x 2) = true ∧ f (x 1,x 2,x 3) = true) := by
  filter_upwards [(window 0).quasiMeasurePreserving.tendsto_ae.eventually
      (first_product_zero ha hr),
    (window 3).quasiMeasurePreserving.tendsto_ae.eventually (last_product_zero ha hr)]
    with x h1 h2
  rintro (hx|hx) ⟨hl,hr'⟩
  · exact h1 (x 0) hx hl hr'
  · exact h2 (x 3) hx hr' hl

theorem last_spectator (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hb : ∀ a b : I, a < lowerCut (flipOuter f) → (b:ℝ) < 1-τ → threshold f (a,b) = 0)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ)) :
    ∀ᵐ i : I, ∀ᵐ y : I, i < lowerCut (flipOuter f) →
      ((i,y) ∈ rightLow f ↔ upperTrace (flipOuter f) i < y) ∧
      (∀ x : I, 0 < x → (x:ℝ) < 1-τ → (f (y,i,x) = true ↔ (i,y) ∈ rightLow f)) :=
  low_spectator (flipOuter_alt ha) ht hu (fun a b ha' hb' => hb b a hb' ha') (flipOuter_strict hr)

#print axioms exterior_product_zero
#print axioms last_spectator
end Colouring.Continuum
