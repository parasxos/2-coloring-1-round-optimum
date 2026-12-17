module

public import Colouring.Common

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace Colouring

section Sampling
variable {X : Type*} [MeasurableSpace X]

def edgeValue (f : X × X × X → Bool) (x : Fin 4 → X) : ℝ :=
  if f (x 0, x 1, x 2) = f (x 1, x 2, x 3) then 1 else 0

noncomputable def agreement (μ : Measure X) (f : X × X × X → Bool) : ℝ :=
  ∫ x, edgeValue f x ∂Measure.pi (fun _ : Fin 4 => μ)

private theorem measurable_edgeValue {f : X × X × X → Bool} (hf : Measurable f) :
    Measurable (edgeValue f) := by
  apply Measurable.ite _ measurable_const measurable_const
  apply measurableSet_eq_fun
  · exact hf.comp (by fun_prop)
  · exact hf.comp (by fun_prop)

/-- The expected zero-one score is the probability of the monochromatic-edge event. -/
theorem agreement_eq_probability (μ : Measure X) {f : X × X × X → Bool} (hf : Measurable f) :
    agreement μ f = (Measure.pi (fun _ : Fin 4 => μ)).real
      {x | f (x 0,x 1,x 2) = f (x 1,x 2,x 3)} := by
  have hm : MeasurableSet {x : Fin 4 → X | f (x 0,x 1,x 2) = f (x 1,x 2,x 3)} :=
    measurableSet_eq_fun (hf.comp (by fun_prop)) (hf.comp (by fun_prop))
  rw [← integral_indicator_one hm]
  unfold agreement
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : f (x 0,x 1,x 2) = f (x 1,x 2,x 3) <;> simp [edgeValue, Set.indicator, h]

private theorem integral_coords {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X × X × X → Bool} (hf : Measurable f)
    (j : Fin 4 → Fin n) (hj : Function.Injective j) :
    (∫ x : Fin n → X, edgeValue f (fun i => x (j i))
        ∂Measure.pi (fun _ : Fin n => μ)) = agreement μ f := by
  let ν := Measure.pi (fun _ : Fin n => μ)
  have he : iIndepFun (fun (i : Fin n) (x : Fin n → X) => x i) ν :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hi := he.precomp (g := j) hj
  have hp : HasLaw (fun (x : Fin n → X) (i : Fin 4) => x (j i))
      (Measure.pi (fun _ : Fin 4 => μ)) ν :=
    hi.hasLaw_pi (fun i => (measurePreserving_eval (fun _ : Fin n => μ) (j i)).hasLaw)
  exact hp.integral_comp (measurable_edgeValue hf).aestronglyMeasurable

private def collisionCharge {n : ℕ} (a b : Fin n) : ℝ :=
  if a = b then 1 else 0

private theorem sum_charge {n : ℕ} (p : ℝ) :
    (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
      (p + collisionCharge a b + collisionCharge a c + collisionCharge a d
        + collisionCharge b c + collisionCharge b d + collisionCharge c d)) =
      (n : ℝ)^4 * p + 6 * (n : ℝ)^3 := by
  classical
  simp [collisionCharge, Finset.sum_add_distrib]
  ring

private theorem lookup_integrable {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X × X × X → Bool} (hf : Measurable f) (j : Fin 4 → Fin n) :
    Integrable (fun x : Fin n → X => edgeValue f (fun i => x (j i)))
      (Measure.pi fun _ : Fin n => μ) := by
  apply (integrable_const (1:ℝ)).mono'
  · apply Measurable.aestronglyMeasurable
    exact (measurable_edgeValue hf).comp (by fun_prop)
  · filter_upwards with x
    unfold edgeValue
    split <;> norm_num

private theorem lookup_expectation_le {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X × X × X → Bool} (hf : Measurable f) (a b c d : Fin n) :
    (∫ x : Fin n → X, edgeValue f (fun i => x (![a,b,c,d] i))
      ∂Measure.pi (fun _ : Fin n => μ)) ≤
      agreement μ f + collisionCharge a b + collisionCharge a c + collisionCharge a d
        + collisionCharge b c + collisionCharge b d + collisionCharge c d := by
  classical
  by_cases distinct : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d
  · rcases distinct with ⟨hab,hac,had,hbc,hbd,hcd⟩
    have hj : Function.Injective (![a,b,c,d] : Fin 4 → Fin n) := by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    rw [integral_coords μ hf _ hj]
    simp [collisionCharge, hab,hac,had,hbc,hbd,hcd]
  · have hn : 0 ≤ agreement μ f := by
      apply integral_nonneg
      intro x
      unfold edgeValue
      split <;> norm_num
    have h1 : (∫ x : Fin n → X, edgeValue f (fun i => x (![a,b,c,d] i))
        ∂Measure.pi (fun _ : Fin n => μ)) ≤ 1 := by
      calc
        _ ≤ ∫ _ : Fin n → X, (1:ℝ) ∂Measure.pi (fun _ : Fin n => μ) := by
          apply integral_mono (lookup_integrable μ hf _) (integrable_const 1)
          intro x
          change edgeValue f _ ≤ 1
          unfold edgeValue
          split <;> norm_num
        _ = _ := by simp
    apply h1.trans
    unfold collisionCharge
    split_ifs <;> simp_all <;> linarith

/-- An arbitrary measurable rule, sampled on an iid finite set of seeds, satisfies the finite
    lower estimate in expectation. Charging the six possible index collisions costs at most 6n³. -/
theorem finite_to_iid_estimate {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X × X × X → Bool} (hf : Measurable f) (L : ℝ)
    (hL : ∀ F : Rule n, L ≤ cost F) :
    L ≤ (n:ℝ)^4 * agreement μ f + 6 * (n:ℝ)^3 := by
  classical
  let ν := Measure.pi (fun _ : Fin n => μ)
  let W := fun (a b c d : Fin n) (x : Fin n → X) =>
    edgeValue f (fun i => x (![a,b,c,d] i))
  have hW : ∀ a b c d, Integrable (W a b c d) ν :=
    fun a b c d => lookup_integrable μ hf ![a,b,c,d]
  have hI : Integrable (fun x => ∑ a, ∑ b, ∑ c, ∑ d, W a b c d x) ν := by
    repeat' (apply integrable_finsetSum; intro _ _)
    apply hW
  calc
    L = ∫ _ : Fin n → X, L ∂ν := by simp [ν]
    _ ≤ ∫ x : Fin n → X, ∑ a, ∑ b, ∑ c, ∑ d, W a b c d x ∂ν := by
      apply integral_mono (integrable_const L) hI
      intro x
      exact hL (fun a b c => f (x a,x b,x c))
    _ = ∑ a, ∑ b, ∑ c, ∑ d, ∫ x, W a b c d x ∂ν := by
      simp only [integral_finsetSum _ (fun _ _ => hW _ _ _ _),
        integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => hW _ _ _ _)),
        integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ =>
          integrable_finsetSum _ (fun _ _ => hW _ _ _ _))),
        integral_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ =>
          integrable_finsetSum _ (fun _ _ => integrable_finsetSum _ (fun _ _ => hW _ _ _ _))))]
    _ ≤ _ := by
      rw [← sum_charge]
      repeat' (apply Finset.sum_le_sum; intro _ _)
      apply lookup_expectation_le μ hf

/-- Uniform finite bounds with O(n³) loss imply the exact bound for every probability
    space and every measurable local rule on its iid seeds. -/
theorem finite_to_iid (K : ℝ)
    (hfinite : ∀ (n : ℕ), 1 ≤ n → ∀ F : Rule n, (13/54:ℝ) * n^4 - K*n^3 ≤ cost F)
    (μ : Measure X) [IsProbabilityMeasure μ] {f : X × X × X → Bool} (hf : Measurable f) :
    (13/54:ℝ) ≤ agreement μ f := by
  by_contra! h
  have hd : 0 < (13/54:ℝ) - agreement μ f := sub_pos.mpr h
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 ((K+6) / ((13/54:ℝ) - agreement μ f)))
  have hnR : 0 < (n:ℝ) := lt_of_le_of_lt (le_max_left ..) hn
  have hnN : 0 < n := by exact_mod_cast hnR
  have hbig := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right ..) hn)
  have he := finite_to_iid_estimate μ hf _ (hfinite n hnN)
  have hh := mul_lt_mul_of_pos_right hbig (pow_pos hnR 3)
  nlinarith only [hh, he]

/-- At the infimum over all measurable deterministic rules, under independent draws. -/
noncomputable def iidOptimum (μ : Measure X) : ℝ :=
  sInf {p : ℝ | ∃ f : X × X × X → Bool, Measurable f ∧ p = agreement μ f}

theorem finite_to_iidOptimum (K : ℝ)
    (hfinite : ∀ (n : ℕ), 1 ≤ n → ∀ F : Rule n, (13/54:ℝ) * n^4 - K*n^3 ≤ cost F)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    (13/54:ℝ) ≤ iidOptimum μ := by
  apply le_csInf
  · exact ⟨_, fun _ => false, measurable_const, rfl⟩
  · rintro p ⟨f, hf, rfl⟩
    exact finite_to_iid K hfinite μ hf

end Sampling
end Colouring
