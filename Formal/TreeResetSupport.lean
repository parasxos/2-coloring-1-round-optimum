module

public import TreeResetMean

@[expose] public section


/-! F04 and F05. The change in the joint moment is exactly the change
in the mean times the mass above the smaller cut. Both the original
and reset rules are admissible under the changed law. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ α T' : ℝ}

lemma reset_joint (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ p, power₄ (lowWeight f s α) p * coll (reset f s) p) - lowJoint f s α =
      (1-(t f:ℝ))*massDiff f α := by
  let w := lowWeight f s α
  let F := fun p => power₃ w p*bits (reset f s) p - power₃ w p*bits f p
  have b := bpower₄ (bLowWeight f s α)
  have he : (∫ p, F p) = massDiff f α := by
    have b' := bpower₃ (bLowWeight f s α)
    have h := reset_mean a hs α
    rw [lowMean,← integral_sub (b'.mul (bbits (reset_meas a.meas s))).int
      (b'.mul (bbits a.meas)).int] at h
    exact h
  rw [lowJoint,← integral_sub (b.mul (bcoll (reset_meas a.meas s))).int (b.mul (bcoll a.meas)).int,
    integral_congr_ae (reset_joint_ae a hs α)]
  change (∫ p : Tree.Quad, old f p.1*F p.2) = _
  rw [Measure.volume_eq_prod,integral_prod_mul (old f) F,old_mass,he]

lemma weighted_support (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (hα : 0 ≤ α) (hT : 0 < T')
    {r : Rule} (hr : Measurable r) :
    T'*(∫ p, power₃ (lowWeight f s α) p*bits r p) -
      (∫ p, power₄ (lowWeight f s α) p*coll r p) ≤ T'*(1+α)^3/3+8*gamma*T'^4 := by
  have hw := bLowWeight f s α
  obtain ⟨B,hB⟩ := hw.bound
  have hl := lowWeight_mass a hs α
  have h := density_support (event_meas hr) hT hw.meas (lowWeight_nn _ _ hα)
    (B:=B) (fun x => (le_abs_self _).trans (hB x)) (hl.trans_gt (by positivity))
  have he : (both (event r)).indicator (1 : Tree.Quad → ℝ) = coll r := by
    funext p
    by_cases h : left p ∈ event r <;> by_cases e : p.2 ∈ event r <;>
      simp [bits,both,coll,indicator,h,e]
  rw [he,hl] at h
  exact h

theorem reset_gain (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (hα : 0 ≤ α) (hT : 0 < T') :
    T'*lowMean f s α - lowJoint f s α +
      max ((T'-(1-(t f:ℝ)))*massDiff f α) 0 ≤ T'*(1+α)^3/3+8*gamma*T'^4 := by
  rw [add_max,add_zero]
  refine max_le ?_ (weighted_support a hs hα hT a.meas)
  have h := weighted_support a hs hα hT (reset_meas a.meas s)
  linarith only [h,reset_joint a hs α,congrArg (T' * ·) (reset_mean a hs α)]

theorem reset_support (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (hα : 0 ≤ α)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let T := τ+ρ*α
    let D := (q f:ℝ)-t f
    let u := 1-(q f:ℝ)-t f
    let δ := u*D-(area f-commonArea f)
    let h := (t f:ℝ)-(1-τ)
    τ*m f s-j f s+(τ+M₀ f τ)*α+base f τ*α^2 + ρ*α*lowMean f s α +
      ((t f:ℝ)+α)*(h+ρ*α)*max (α*D-δ) 0 ≤ T*(1+α)^3/3+8*gamma*T^4 := by
  intro T D u δ h
  have hu : 0 ≤ h+ρ*α := add_nonneg
    (sub_nonneg.mpr a.cuts.2.2.2.1.le) (mul_nonneg hρ hα)
  have hv := add_nonneg (t f).2.1 hα
  have hT : 0 < T := add_pos_of_pos_of_nonneg a.pos (mul_nonneg hρ hα)
  have hi := reset_gain a hs hα hT
  have hh : max ((T-(1-(t f:ℝ)))*massDiff f α) 0 =
      ((t f:ℝ)+α)*(h+ρ*α)*max (α*D-δ) 0 := by
    rw [mul_max_of_nonneg _ _ (mul_nonneg hv hu),mul_zero]
    congr 1
    unfold h T massDiff δ u D
    ring
  rw [hh] at hi
  rw [← low_gain a hs]
  dsimp only [T,D,u,δ] at hi ⊢
  linarith only [hi]

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.reset_support
