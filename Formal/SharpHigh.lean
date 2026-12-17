module

public import SharpHighCount
public import SharpHighDensity

@[expose] public section


/-! The high-type insertion of alt-contact §1 at an arbitrary
positive price. The old law may already contain the additional
initial mass. No optimality assumption on the old law is used. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree High

theorem high_support {f : Rule} {A B : Set (I × I)} {q : I} {w : I → ℝ} {β τ : ℝ}
    (hf : Measurable f) (hw : Bounded w) (hn : ∀ x, 0 ≤ w x) (hl : 0 < ∫ x, w x)
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hd : Disjoint A B)
    (hq : ∀ p ∈ A, q < p.2)
    (ha : ∀ᵐ p : T, p.2 ∈ A → f p = true)
    (hb : ∀ᵐ p : T, (p.1,p.2.1) ∈ B → f p = true)
    (hβ : 0 ≤ β) (ht : 0 < τ) :
    let l := ∫ x, w x
    let s := ∫ x in Ioi q, w x
    let U := ∫ p in A, w p.1*w p.2
    let W := ∫ p in B, w p.1*w p.2
    let m := ∫ p, power₃ w p * bits f p
    let j := ∫ p, power₄ w p * coll f p
    τ*m-j + β*(2*τ*l^2-2*m+(l-τ)*(U+W)) +
      β^2*(2*U+W-(l-τ)*(s+l))-s*β^3 ≤ τ*(l+β)^3/3 + 8*gamma*τ^4 := by
  let μ := oldLaw w
  have : IsFiniteMeasure μ := old_finite hw
  have hu : μ.real univ = ∫ x, w x := (old_single hw.meas hn MeasurableSet.univ).trans setIntegral_univ
  have h₀ : ∀ᵐ x ∂μ, x ≠ 0 := (withDensity_absolutelyContinuous _ _).ae_le
    (volume.ae_ne (0:I))
  have h₁ := mean_count (event_meas hf) hA hB q h₀ hβ
  have h₂ := collision_count (event_meas hf) hA hB hd hq h₀ hβ
    ((old_ac hw.meas).ae_le ha) ((old_ac hw.meas).ae_le hb)
  have he := raw_support (insert_meas (event_meas hf) hA hB q) (extend μ β) ht (by
    rw [High.mass μ hβ,hu]
    exact add_pos_of_pos_of_nonneg hl hβ)
  rw [h₁,h₂,High.mass μ hβ] at he
  dsimp only at he ⊢
  rw [hu,old_single hw.meas hn measurableSet_Ioi,old_pair hw.meas hn hA,
    old_pair hw.meas hn hB,old_mean hf hw.meas hn,old_joint hf hw.meas hn] at he
  linarith only [he]

#print axioms high_support
end Colouring.Continuum.Collapse
