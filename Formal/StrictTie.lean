module

public import StrictTieTest

@[expose] public section

/-!
M05. Score-neutral flips on arbitrary subsets of an isolated region
test every measurable rectangle. Rectangular uniqueness yields a joint
a.e. identity without imposing any monotonicity on the optimizing rule.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

private theorem rectangle {k : T × I → ℝ} (hi : Integrable k volume)
    (ht : ∀ (s : Set T) (t : Set I), MeasurableSet s → MeasurableSet t →
      (∫ p in s ×ˢ t, k p) = 0) : k =ᵐ[volume] 0 := by
  apply hi.ae_eq_of_withDensityᵥ_eq (integrable_zero _ _ _)
  rw [withDensityᵥ_zero]
  have e (s : Set T) (t : Set I) (hs : MeasurableSet s) (ht' : MeasurableSet t) :
      volume.withDensityᵥ k (s ×ˢ t) = 0 := by
    rw [withDensityᵥ_apply hi (hs.prod ht'),ht s t hs ht']
  apply VectorMeasure.ext_of_generateFrom _ _ generateFrom_prod.symm isPiSystem_prod
  · rw [← univ_prod_univ]
    exact e _ _ MeasurableSet.univ MeasurableSet.univ
  · rintro - ⟨s,hs,t,ht',rfl⟩
    exact e s t hs ht'

variable {f : Rule} {τ : ℝ}

private theorem tied_bit (hf : Measurable f) (opt : Best τ (event f)) (b : Bool) :
    ∀ᵐ x : T, incident f x = τ → f x = b → ∀ᵐ l : I, tieKernel τ f (x,l) = 0 := by
  apply isolate_ae
  intro s hs hi
  let U := s ∩ {x | incident f x = τ} ∩ {x | f x = b}
  have hu : MeasurableSet U := (hs.inter (measurableSet_eq_fun
    (meas_incident hf) measurable_const)).inter (measurableSet_eq_fun hf measurable_const)
  let W := U ×ˢ (univ : Set I)
  have hw : MeasurableSet W := hu.prod MeasurableSet.univ
  have e : W.indicator (tieKernel τ f) =ᵐ[volume] 0 := by
    apply rectangle ((tieKernel_int hf τ).indicator hw)
    intro a t ha ht
    have eq : a ×ˢ t ∩ W = (a ∩ U) ×ˢ t := by ext; simp [W]; tauto
    rw [setIntegral_indicator hw,eq]
    exact tie_test hf opt (ha.inter hu) (fun x ex ey => hi x ex.2.1.1 ey.2.1.1)
      (fun x hx => hx.2.1.2) (b:=b) (fun x hx => hx.2.2) ht
  rw [Measure.volume_eq_prod] at e
  filter_upwards [Measure.ae_ae_of_ae_prod e] with x hx
  intro xs hτ xb
  filter_upwards [hx] with l hl
  have hw' : (x,l) ∈ W := ⟨⟨⟨xs,hτ⟩,xb⟩,mem_univ _⟩
  rwa [indicator_of_mem hw'] at hl

/-- Almost every tied triple sees a constant sum at the two adjacent windows.
No sorting of the ranks is needed. -/
theorem tie_identity (hf : Measurable f) (opt : Best τ (event f)) :
    ∀ᵐ x : T, incident f x = τ → ∀ᵐ l : I,
      bit (prior f x l) + bit (after f x l) = τ := by
  filter_upwards [tied_bit hf opt true,tied_bit hf opt false] with x h₁ h₀
  intro h
  have e : ∀ᵐ l : I, tieKernel τ f (x,l) = 0 := by
    cases ex : f x
    · exact h₀ h ex
    · exact h₁ h ex
  filter_upwards [e] with l hl
  simp only [tieKernel] at hl
  linarith

theorem interior_no_ties (hf : Measurable f) (opt : Best τ (event f))
    (hτ : 0 < τ) (hτ' : τ < 1) :
    ∀ᵐ x : T, incident f x ≠ τ := by
  filter_upwards [tie_identity hf opt] with x hx
  intro e
  obtain ⟨l,hl⟩ := (hx e).exists
  unfold bit at hl
  split_ifs at hl <;> linarith

#print axioms tie_identity
#print axioms interior_no_ties
end Colouring.Continuum
