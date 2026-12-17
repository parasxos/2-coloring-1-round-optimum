module

public import TreeLiftMoment

@[expose] public section

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree
open Collapse (Bounded)

variable {f : Rule} {g : I → ℝ} {a z c τ : ℝ}


private lemma mark_every {n : ℕ} (e : Fin n → Fin 4) {G : Q → ℝ}
    (hG : Bounded G) {S : Set I} (hs:MeasurableSet S) :
    (∫ x : Q, (∑ i, S.indicator (1:I→ℝ) (x (e i)))*G x) =
      (∫ y in S, ∑ i, slot G (e i) y) := by
  let k := S.indicator (1:I→ℝ)
  have hk : Bounded k := Bounded.one.indicator hs
  have hb (i : Fin n) : Integrable (fun x : Q => k (x (e i))*G x) volume :=
    ((hk.comp (measurable_pi_apply (e i))).mul hG).int
  rw [integral_finsetSum _ (fun i _ => (slot_int hG.int _).integrableOn)]
  simp_rw [slot_integral hG.int hs]
  rw [← integral_finsetSum _ (fun i _ => hb i)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [← Finset.sum_mul,k]

theorem all_deriv (hf : Measurable f) {S : Set I} (hs : MeasurableSet S) (τ : ℝ) :
    HasDerivAt (fun x => residual f τ (weight (S.indicator (1:I→ℝ)) x))
      ((∫ y in S, clone τ (event f) y)) 0 := by
  let g := S.indicator (1:I→ℝ)
  have hg := Bounded.one.indicator hs
  have hb (i : Fin 4) : Bounded (fun x : Q => g (x i)) := hg.comp (measurable_pi_apply i)
  have hm := mean_bd hf
  have hj := joint_bd hf
  have h₃ := (ProductLaw.prepend (hb 1) (ProductLaw.prepend (hb 2)
    (ProductLaw.one (hb 3)))).diff hm
  have h₄ := (four_deriv hg).diff hj
  have hv := (h₃.const_mul τ).sub h₄
  have hi : Integrable (fun y => ∑ i : Fin 3, slot (meanField (event f)) i.succ y) volume :=
    integrable_finsetSum _ fun i _ => slot_int hm.int _
  have hx : Integrable (fun y => ∑ i : Fin 4, slot (jointField (event f)) i y) volume :=
    integrable_finsetSum _ fun i _ => slot_int hj.int _
  unfold clone
  rw [integral_sub (hi.const_mul _).integrableOn hx.integrableOn,
    integral_const_mul,
    ← mark_every Fin.succ hm hs]
  erw [← mark_every id hj hs]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  unfold oneSlot at hv
  simp only [add_assoc] at hv
  exact hv

#print axioms all_deriv
end Colouring.Continuum.WeightedLayer
