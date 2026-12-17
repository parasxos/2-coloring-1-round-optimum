module

public import TreeWeightedStationarity

@[expose] public section


/-! W06. Noncentered low transfer. The unweighted residual gain
has three placements for the mean and four for the product. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree
open Collapse (Bounded)

variable {f : Rule} {g : I → ℝ} {a z c τ : ℝ}


def residual (f : Rule) (τ : ℝ) (w : I → ℝ) :=
  τ*(∫ x : Q, w (x 1)*(w (x 2)*w (x 3))*meanField (event f) x)-
    (∫ x : Q, power₄ w (order4 x)*jointField (event f) x)

def lawLow (r : I) (c : ℝ) (i : I) := c⁻¹*(Iio r).indicator (1:I→ℝ) i

variable {r : I}

lemma lawLow_bd (r : I) (c : ℝ) : Bounded (lawLow r c) :=
  (Bounded.const _).mul (Bounded.one.indicator measurableSet_Iio)

private lemma mark_sum {n : ℕ} (e : Fin n → Fin 4) {G : Q → ℝ}
    (hG : Bounded G) (r : I) (c : ℝ) :
    (∫ x : Q, (∑ i, lawLow r c (x (e i)))*G x) =
      c⁻¹*(∫ y in Iio r, ∑ i, slot G (e i) y) := by
  let k := (Iio r).indicator (1:I→ℝ)
  have hk : Bounded k := Bounded.one.indicator measurableSet_Iio
  have hb (i : Fin n) : Integrable (fun x : Q => k (x (e i))*G x) volume :=
    ((hk.comp (measurable_pi_apply (e i))).mul hG).int
  rw [integral_finsetSum _ (fun i _ => (slot_int hG.int _).integrableOn)]
  simp_rw [slot_integral hG.int measurableSet_Iio]
  rw [← integral_finsetSum _ (fun i _ => hb i),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [lawLow,← Finset.mul_sum,← Finset.sum_mul,k,mul_assoc]

lemma mean_bd (hf : Measurable f) : Bounded (meanField (event f)) :=
  (Bounded.one.indicator (event_meas hf)).comp
    ((measurable_pi_apply 1).prodMk ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))

lemma joint_bd (hf : Measurable f) : Bounded (jointField (event f)) :=
  (Bounded.one.indicator (both_meas (event_meas hf))).comp order4_pres.measurable

theorem residual_deriv (hf : Measurable f) (r : I) (τ c : ℝ) :
    HasDerivAt (fun x => residual f τ (weight (lawLow r c) x))
      (c⁻¹*(∫ y in Iio r, clone τ (event f) y)) 0 := by
  let g := lawLow r c
  have hg := lawLow_bd r c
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
    integral_const_mul,mul_sub,mul_left_comm _ τ,
    ← mark_sum Fin.succ hm r c]
  erw [← mark_sum id hj r c]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero]
  unfold oneSlot at hv
  simp only [add_assoc] at hv
  exact hv

#print axioms residual_deriv
end Colouring.Continuum.WeightedLayer
