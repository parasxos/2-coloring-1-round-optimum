module

public import TreePairPatch
public import Positive
public import TreeContact

@[expose] public section


/-!
M06. Ordered-pair best response against every jointly measurable family
of two replacement sections. The shared-pair interaction is retained
exactly. Only the negligible diagonal of the two free ranks is omitted.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

namespace PairStep

open Classical in
def trial (e : (P × I) ≃ᵐ T) (U : P → Set I) (x : T) : Bool :=
  if (e.symm x).2 ∈ U (e.symm x).1 then true else false

lemma trial_meas (e : (P × I) ≃ᵐ T) {U : P → Set I}
    (hu : MeasurableSet {z : P × I | z.2 ∈ U z.1}) : Measurable (trial e U) :=
  Measurable.ite (hu.preimage e.symm.measurable) measurable_const measurable_const

lemma price_int {F : I → ℝ} (h : Measurable F) (hb : ∀ i, F i ∈ Icc (0:ℝ) 1) :
    Integrable F volume := by
  refine Integrable.of_bound h.aestronglyMeasurable 1 ?_
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
  exact (hb x).2

lemma row_change {f : Rule} (hf : Measurable f) (e : (P × I) ≃ᵐ T)
    {U : P → Set I} (hu : MeasurableSet {z : P × I | z.2 ∈ U z.1})
    (τ D : ℝ) (p : P) {F : I → ℝ} (hF : Integrable F volume)
    (hi : ∀ z, incident f (e (p,z)) = F z + D) :
    let m := volume.real {z | e (p,z) ∈ event f}
    row e (diff f (trial e U)) p = volume.real (U p) - m ∧
    row e (linear (2-2*τ) f (trial e U)) p =
      (τ-D)*(volume.real (U p)-m) - (∫ z in U p, F z) + ∫ z, bits f (e (p,z))*F z := by
  let A := U p
  let B := {z | e (p,z) ∈ event f}
  have ha : MeasurableSet A := hu.preimage (measurable_const.prodMk measurable_id)
  have hb : MeasurableSet B :=
    (event_meas hf).preimage (e.measurable.comp (measurable_const.prodMk measurable_id))
  have da : Integrable (A.indicator (1 : I → ℝ)) volume := (integrable_const 1).indicator ha
  have db : Integrable (B.indicator (1 : I → ℝ)) volume := (integrable_const 1).indicator hb
  have he (z : I) : diff f (trial e U) (e (p,z)) =
      A.indicator (1 : I → ℝ) z - B.indicator (1 : I → ℝ) z := by
    have eq : e.symm (e (p,z)) = (p,z) := e.symm_apply_apply _
    by_cases hz : z ∈ U p <;> cases he : f (e (p,z)) <;> simp [trial,diff,bit,A,B,event,indicator,eq,hz,he]
  have hD : Integrable (fun z => diff f (trial e U) (e (p,z))) volume := by
    simp_rw [he]
    exact da.sub db
  have h₁ : row e (diff f (trial e U)) p = volume.real A - volume.real B := by
    unfold row
    simp_rw [he]
    rw [integral_sub da db,integral_indicator_one ha,integral_indicator_one hb]
  refine ⟨h₁,?_⟩
  have hbF (z : I) : bits f (e (p,z))*F z = B.indicator F z := by
    by_cases hz : e (p,z) ∈ event f <;> simp [bits,B,indicator,hz]
  have h₂ (z : I) : linear (2-2*τ) f (trial e U) (e (p,z)) =
      (τ-D)*diff f (trial e U) (e (p,z)) - A.indicator F z + B.indicator F z := by
    rw [linear,hi,he]
    by_cases hx : z ∈ A <;> by_cases hy : z ∈ B <;>
      simp [indicator,hx,hy] <;> ring
  unfold row at h₁ ⊢
  simp_rw [h₂,hbF]
  erw [integral_add ((hD.const_mul _).sub (hF.indicator ha)) (hF.indicator hb),
    integral_sub (hD.const_mul _) (hF.indicator ha),integral_const_mul,
    h₁,integral_indicator ha]

end PairStep

open PairStep in
theorem ordered_response_of_gain {τ : ℝ} {f : Rule} (hf : Measurable f)
    (U V : I × I → Set I)
    (hU : MeasurableSet {z : (I × I) × I | z.2 ∈ U z.1})
    (hV : MeasurableSet {z : (I × I) × I | z.2 ∈ V z.1})
    (ho : ∀ᵐ p, PairStep.gain (2-2*τ) f (trial inward U) (trial outward V) p ≤ 0) :
    ∀ᵐ p : I × I,
      τ*(volume.real (U p)+volume.real (V p))-volume.real (U p)*volume.real (V p)-
        (∫ z in U p, Tree.incoming (event f) (z,p.1))-(∫ w in V p, Tree.outgoing (event f) (p.2,w)) ≤
      τ*(Tree.incoming (event f) p + Tree.outgoing (event f) p)-
        Tree.incoming (event f) p * Tree.outgoing (event f) p -
        (∫ z, bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1))-
        (∫ w, bits f (p.1,p.2,w)*Tree.outgoing (event f) (p.2,w)) := by
  have hN := incoming_meas (event_meas hf)
  have hD : Measurable (Tree.outgoing (event f)) :=
    (mass_meas (f := fun p : I × I => fun z => f (p.1,p.2,z)) (hf.comp (by fun_prop))).subtype_val
  filter_upwards [ho] with p hp
  have h₁ : Integrable (fun z => Tree.incoming (event f) (z,p.1)) volume :=
    price_int (hN.comp (measurable_id.prodMk measurable_const))
      (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have h₂ : Integrable (fun w => Tree.outgoing (event f) (p.2,w)) volume :=
    price_int (hD.comp (measurable_const.prodMk measurable_id))
      (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  obtain ⟨h₃,h₄⟩ := row_change hf inward hU τ (Tree.outgoing (event f) p) p h₁ (fun _ => rfl)
  obtain ⟨h₅,h₆⟩ := row_change hf outward hV τ (Tree.incoming (event f) p) p h₂ (fun _ => add_comm _ _)
  rw [PairStep.gain,h₃,h₄,h₅,h₆] at hp
  change (τ-Tree.outgoing (event f) p)*(volume.real (U p)-Tree.incoming (event f) p) -
      (∫ z in U p, Tree.incoming (event f) (z,p.1)) +
      (∫ z, bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1)) +
    ((τ-Tree.incoming (event f) p)*(volume.real (V p)-Tree.outgoing (event f) p) -
      (∫ w in V p, Tree.outgoing (event f) (p.2,w)) +
      (∫ w, bits f (p.1,p.2,w)*Tree.outgoing (event f) (p.2,w))) -
    (volume.real (U p)-Tree.incoming (event f) p)*(volume.real (V p)-Tree.outgoing (event f) p) ≤ 0 at hp
  linarith only [hp]

open PairStep in
theorem ordered_response {τ : ℝ} {f : Rule} (hf : Measurable f) (ho : Optimal (2-2*τ) f)
    (U V : I × I → Set I)
    (hU : MeasurableSet {z : (I × I) × I | z.2 ∈ U z.1})
    (hV : MeasurableSet {z : (I × I) × I | z.2 ∈ V z.1}) :
    ∀ᵐ p : I × I,
      τ*(volume.real (U p)+volume.real (V p))-volume.real (U p)*volume.real (V p)-
        (∫ z in U p, Tree.incoming (event f) (z,p.1))-(∫ w in V p, Tree.outgoing (event f) (p.2,w)) ≤
      τ*(Tree.incoming (event f) p + Tree.outgoing (event f) p)-
        Tree.incoming (event f) p * Tree.outgoing (event f) p -
        (∫ z, bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1))-
        (∫ w, bits f (p.1,p.2,w)*Tree.outgoing (event f) (p.2,w)) :=
  ordered_response_of_gain hf U V hU hV
    (ordered_gain hf (trial_meas inward hU) (trial_meas outward hV) ho)

end Colouring.Continuum
#print axioms Colouring.Continuum.ordered_response
