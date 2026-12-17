module

public import TreeDensity

@[expose] public section


/-!
First and second variations along arbitrary bounded signed densities.
Expanding the four factors counts every pair of slots once.
-/
open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Tree

private lemma sign_coeff {a b c d : ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, t*a + t^2*b + t^3*c + t^4*d ≤ 0) : a = 0 ∧ b ≤ 0 := by
  let p := fun t : ℝ => t*a + t^2*b + t^3*c + t^4*d
  have hm : IsLocalMax p 0 := by simpa [IsLocalMax, IsMaxFilter, p] using h
  have hd : HasDerivAt p a 0 := by
    have H := hasDerivAt_id' (0:ℝ)
    simpa [p] using! ((((H.mul_const a).add ((H.pow 2).mul_const b)).add
      ((H.pow 3).mul_const c)).add ((H.pow 4).mul_const d))
  have ha := hm.hasDerivAt_eq_zero hd
  refine ⟨ha,?_⟩
  have ht : Continuous (fun t : ℝ => b+t*c+t^2*d) := by fun_prop
  have hl : Tendsto (fun t : ℝ => b+t*c+t^2*d) (𝓝[>] 0) (𝓝 b) := by
    simpa using (ht.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
  apply le_of_tendsto hl
  filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with t ht he
  apply nonpos_of_mul_nonpos_right _ (pow_pos (show 0 < t from ht) 2)
  rw [ha] at he
  linarith

def order4 (x : Continuum.Q) : Quad := (x 0,x 1,x 2,x 3)

theorem order4_pres : MeasurePreserving order4 volume volume :=
  ((MeasurePreserving.id (volume : Measure I)).prod Continuum.triple_pres).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => I) 0)

def field (τ : ℝ) (f : Event) (x : Continuum.Q) := payoff τ f (order4 x)
def oneSlot (g : I → ℝ) (x : Continuum.Q) := g (x 0)+g (x 1)+g (x 2)+g (x 3)
def twoSlots (g : I → ℝ) (x : Continuum.Q) :=
  g (x 0)*g (x 1)+g (x 0)*g (x 2)+g (x 0)*g (x 3)+
  g (x 1)*g (x 2)+g (x 1)*g (x 3)+g (x 2)*g (x 3)
private def threeSlots (g : I → ℝ) (x : Continuum.Q) :=
  g (x 0)*g (x 1)*g (x 2)+g (x 0)*g (x 1)*g (x 3)+
  g (x 0)*g (x 2)*g (x 3)+g (x 1)*g (x 2)*g (x 3)
private def fourSlots (g : I → ℝ) (x : Continuum.Q) :=
  g (x 0)*g (x 1)*g (x 2)*g (x 3)

variable {f : Event} {τ : ℝ}

lemma field_int (hf : MeasurableSet f) (τ : ℝ) : Integrable (field τ f) volume :=
  order4_pres.integrable_comp_of_integrable (payoff_int hf τ)

lemma field_zero (hf : MeasurableSet f) (τ : ℝ) : (∫ x, field τ f x) = 0 := by
  unfold field
  rw [← integral_map order4_pres.aemeasurable (payoff_meas hf τ).aestronglyMeasurable,
    order4_pres.map_eq, payoff_zero hf τ]

set_option maxHeartbeats 600000 in
theorem Best.variations (h : Best τ f) (hf : MeasurableSet f)
    {g : I → ℝ} (hg : Measurable g) {B : ℝ} (hb : ∀ x, |g x| ≤ B) :
    (∫ x, oneSlot g x * field τ f x) = 0 ∧
    (∫ x, twoSlots g x * field τ f x) ≤ 0 := by
  have hm (i : Fin 4) : Measurable (fun x : Continuum.Q => g (x i)) :=
    hg.comp (measurable_pi_apply i)
  have n₁ : ∀ᵐ x, ‖oneSlot g x‖ ≤ 4*B := by
    filter_upwards with x
    unfold oneSlot
    rw [Real.norm_eq_abs]
    have h' i := abs_le.mp (hb (x i))
    apply abs_le.mpr
    constructor <;> linarith [h' 0,h' 1,h' 2,h' 3]
  have h₂ (x : Continuum.Q) (i j : Fin 4) : |g (x i)*g (x j)| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb (x i)))
  have n₂ : ∀ᵐ x, ‖twoSlots g x‖ ≤ 6*B^2 := by
    filter_upwards with x
    unfold twoSlots
    rw [Real.norm_eq_abs]
    have h' i j := abs_le.mp (h₂ x i j)
    apply abs_le.mpr
    constructor <;> linarith [h' 0 1,h' 0 2,h' 0 3,h' 1 2,h' 1 3,h' 2 3]
  have n₃ : ∀ᵐ x, ‖threeSlots g x‖ ≤ 4*B^3 := by
    filter_upwards with x
    have h' (i j k : Fin 4) : |g (x i)*g (x j)*g (x k)| ≤ B^3 := by
      rw [abs_mul,pow_succ]
      exact mul_le_mul (h₂ x i j) (hb _) (abs_nonneg _) (sq_nonneg _)
    unfold threeSlots
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    constructor <;> linarith [abs_le.mp (h' 0 1 2),abs_le.mp (h' 0 1 3),
      abs_le.mp (h' 0 2 3),abs_le.mp (h' 1 2 3)]
  have n₄ : ∀ᵐ x, ‖fourSlots g x‖ ≤ B^4 := by
    filter_upwards with x
    unfold fourSlots
    rw [Real.norm_eq_abs,mul_assoc _ (g (x 2)),abs_mul,show B^4=B^2*B^2 by ring]
    exact mul_le_mul (h₂ x 0 1) (h₂ x 2 3) (abs_nonneg _) (sq_nonneg _)
  have hi := field_int hf τ
  have i₁ := hi.bdd_mul (show Measurable (oneSlot g) by unfold oneSlot; fun_prop).aestronglyMeasurable n₁
  have i₂ := hi.bdd_mul (show Measurable (twoSlots g) by unfold twoSlots; fun_prop).aestronglyMeasurable n₂
  have i₃ := hi.bdd_mul (show Measurable (threeSlots g) by unfold threeSlots; fun_prop).aestronglyMeasurable n₃
  have i₄ := hi.bdd_mul (show Measurable (fourSlots g) by unfold fourSlots; fun_prop).aestronglyMeasurable n₄
  apply sign_coeff (c := ∫ x, threeSlots g x * field τ f x) (d := ∫ x, fourSlots g x * field τ f x)
  filter_upwards [h.local hf hg hb] with t ht
  have hw : Measurable (fun p => power₄ (weight g t) p * payoff τ f p) := by
    apply Measurable.mul _ (payoff_meas hf τ)
    unfold power₄ weight
    fun_prop
  have H := integral_map (μ := volume) order4_pres.aemeasurable hw.aestronglyMeasurable
  rw [order4_pres.map_eq] at H
  rw [H] at ht
  simp only [← integral_const_mul]
  rw [← integral_add (i₁.const_mul t) (i₂.const_mul (t^2))]
  have i₁₂ : Integrable (fun x => t*(oneSlot g x * field τ f x)+t^2*(twoSlots g x * field τ f x)) volume :=
    (i₁.const_mul t).add (i₂.const_mul _)
  rw [← integral_add i₁₂ (i₃.const_mul (t^3))]
  have i₁₂₃ : Integrable (fun x => t*(oneSlot g x * field τ f x)+t^2*(twoSlots g x * field τ f x)+
      t^3*(threeSlots g x * field τ f x)) volume := i₁₂.add (i₃.const_mul _)
  rw [← integral_add i₁₂₃ (i₄.const_mul (t^4))]
  have hsum : (fun x => t*(oneSlot g x * field τ f x)+t^2*(twoSlots g x * field τ f x)+
      t^3*(threeSlots g x * field τ f x)+t^4*(fourSlots g x * field τ f x)) =
      (fun x => power₄ (weight g t) (order4 x)*payoff τ f (order4 x) - field τ f x) := by
    funext x
    unfold oneSlot twoSlots threeSlots fourSlots field power₄ weight order4
    ring
  have it : Integrable (fun x => power₄ (weight g t) (order4 x)*payoff τ f (order4 x)) volume := by
    have i := ((i₁₂₃.add (i₄.const_mul (t^4))).add hi)
    exact i.congr (Eventually.of_forall fun x => (sub_eq_iff_eq_add.mp (congrFun hsum x).symm).symm)
  rw [hsum,integral_sub it hi,field_zero hf τ,sub_zero]
  exact ht

end Colouring.Tree
