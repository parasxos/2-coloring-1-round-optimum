module

public import TreeWeightedLaw

@[expose] public section


/-! W06. Centering the indicator of each measurable set gives
the almost-everywhere insertion equation, including the derivative
of the incoming pair and the intermediate-rank interface. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree
open Collapse (Bounded)

variable {f : Rule} {g : I → ℝ} {a z c τ : ℝ}


def centeredTest (A : Set I) (x : I) := A.indicator (1:I→ℝ) x-volume.real A

lemma centered_int {A : Set I} (hA : MeasurableSet A) :
    (∫ x, centeredTest A x)=0 := by
  unfold centeredTest
  erw [integral_sub ((integrable_const 1).indicator hA) (integrable_const _),
    integral_indicator_one hA,integral_const,probReal_univ,one_smul,sub_self]

lemma test_field (hf : Measurable f) {A : Set I} (hA : MeasurableSet A) (τ : ℝ) :
    (∫ x, oneSlot (centeredTest A) x*field τ (event f) x) =
      ∫ x in A, insertion τ (event f) x := by
  have hi := field_int (event_meas hf) τ
  let g := A.indicator (1:I→ℝ)
  have hg : Bounded g := Bounded.one.indicator hA
  have hw (i : Fin 4) : Integrable (fun y : Q => g (y i)*field τ (event f) y) volume :=
    ((hg.comp (measurable_pi_apply i)).mul
      ((Collapse.bpayoff hf τ).comp order4_pres.measurable)).int
  unfold insertion
  rw [integral_finsetSum _ (fun i _ => (slot_int hi i).integrableOn)]
  simp_rw [slot_integral hi hA]
  rw [← integral_finsetSum _ (fun i _ => hw i)]
  have he : (∫ x, (4*volume.real A)*field τ (event f) x) = 0 := by
    rw [integral_const_mul,field_zero (event_meas hf),mul_zero]
  have hs := integral_sub (integrable_finsetSum Finset.univ (fun i _ => hw i)) (hi.const_mul (4*volume.real A))
  rw [he,sub_zero] at hs
  erw [← hs]
  apply integral_congr_ae
  filter_upwards with x
  simp only [oneSlot,centeredTest,Fin.sum_univ_four,g]
  ring

lemma test_premium (hf : Measurable f) {A : Set I} (hA : MeasurableSet A)
    (a z c : ℝ) :
    (∫ x, centeredTest A x*premium f a z c x) =
      ∫ x in A, premium f a z c x-(∫ i, premium f a z c i) := by
  have hb := (bcharges hf a z c).int
  have he : (fun x => centeredTest A x*premium f a z c x) =
      fun x => A.indicator (premium f a z c) x-volume.real A*premium f a z c x := by
    funext x
    by_cases h : x∈A <;> simp [centeredTest,h]
    ring
  rw [he,integral_sub (hb.indicator hA) (hb.const_mul _),integral_indicator hA,
    integral_const_mul,integral_sub hb.integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul]

theorem Fixed.stationary (h : Fixed f τ a z c) (hf : Measurable f)
    (ha : 0 < a) : ∃ t, Stationary f τ a z c t := by
  have hi := field_int (event_meas hf) τ
  have hh : Integrable (insertion τ (event f)) volume :=
    integrable_finsetSum _ (fun i _ => slot_int hi i)
  have hb := (bcharges hf a z c).int
  let m := ∫ x, premium f a z c x
  have hz : (fun x => a^3*insertion τ (event f) x+(premium f a z c x-m)) =ᵐ[volume] 0 := by
    apply ((hh.const_mul _).add (hb.sub (integrable_const _))).ae_eq_zero_of_forall_setIntegral_eq_zero
    intro A hA _
    have hg : Bounded (centeredTest A) :=
      (Bounded.one.indicator hA).sub (Bounded.const _)
    have he := first_variation hf h hg (centered_int hA)
    rw [test_field hf hA,test_premium hf hA] at he
    simp only [Pi.add_apply,Pi.sub_apply]
    erw [integral_add (hh.const_mul _).integrableOn (hb.sub (integrable_const _)).integrableOn,
      integral_const_mul]
    apply (mul_left_cancel₀ ha.ne')
    simp only [mul_zero, Pi.sub_apply]
    linarith only [he]
  refine ⟨a^3*(3*τ*M (event f)-4*J (event f))+m,?_⟩
  filter_upwards [hz] with x hx
  rw [score_eq]
  simp only [insertion,slot_field (event_meas hf),Pi.zero_apply,
    Fin.sum_univ_succ,slot_mean_zero (event_meas hf),Fin.sum_univ_zero] at hx
  simp only [clone,Fin.sum_univ_succ,Fin.sum_univ_zero]
  linarith only [hx]

#print axioms Fixed.stationary
end Colouring.Continuum.WeightedLayer
