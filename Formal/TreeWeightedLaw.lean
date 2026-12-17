module

public import TreeWeightedPremium

@[expose] public section


/-! W06. Fixed-interface first variation. The centered payoff includes
one unused rank in the mean, whose density has integral one. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree
open Collapse (Bounded)

variable {f : Rule} {g : I → ℝ} {a z c τ : ℝ}


def score (f : Rule) (τ a z c : ℝ) (w : I → ℝ) :=
  a^4*(∫ p : Tree.Quad, power₄ w p*payoff τ (event f) p)+charges f a z c w

def Fixed (f : Rule) (τ a z c : ℝ) := ∀ w : I → ℝ, Bounded w →
  (∀ i, 0≤w i) → (∫ i, w i)=1 → score f τ a z c w ≤ score f τ a z c 1

lemma local_max (h : Fixed f τ a z c) (hg : Bounded g) (hm : (∫ i,g i)=0) :
    IsLocalMax (fun t => score f τ a z c (weight g t)) 0 := by
  obtain ⟨B,hB⟩ := hg.bound
  have hl : Tendsto (fun t : ℝ => |t| * B) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).abs.mul_const B)
  unfold IsLocalMax IsMaxFilter
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with t ht
  change score f τ a z c (weight g t) ≤ score f τ a z c (weight g 0)
  rw [show weight g 0=1 by ext i; simp [weight]]
  refine h _ ((ProductLaw.one hg).bd t) ?_ ?_
  · intro i
    have hn := (abs_mul t (g i)).trans_le
      ((mul_le_mul_of_nonneg_left (hB i) (abs_nonneg t)).trans ht.le)
    unfold weight
    linarith only [(abs_le.mp hn).1]
  unfold weight
  rw [integral_add (integrable_const _) (hg.int.const_mul _),integral_const_mul,
    hm,integral_const,probReal_univ,one_smul,mul_zero,add_zero]

lemma first_variation (hf : Measurable f) (h : Fixed f τ a z c) (hg : Bounded g)
    (hm : (∫ i,g i)=0) :
    a^4*(∫ x, oneSlot g x*field τ (event f) x) +
      a*(∫ i, g i*premium f a z c i) = 0 := by
  have he (t : ℝ) :
      (∫ p : Tree.Quad, power₄ (weight g t) p*payoff τ (event f) p) =
      ∫ x, power₄ (weight g t) (order4 x)*field τ (event f) x := by
    have hw : Measurable (fun p => power₄ (weight g t) p * payoff τ (event f) p) := by
      apply Measurable.mul _ (payoff_meas (event_meas hf) τ)
      exact (Collapse.bpower ((Bounded.const t).mul hg)).meas
    have H := integral_map (μ := volume) order4_pres.aemeasurable hw.aestronglyMeasurable
    rw [order4_pres.map_eq] at H
    exact H
  apply (local_max h hg hm).hasDerivAt_eq_zero
  unfold score
  simp_rw [he]
  have hi : Bounded (field τ (event f)) :=
    (Collapse.bpayoff hf τ).comp order4_pres.measurable
  exact (((four_deriv hg).diff hi).const_mul (a^4)).add (charges_deriv hf hg a z c)

#print axioms first_variation
end Colouring.Continuum.WeightedLayer
