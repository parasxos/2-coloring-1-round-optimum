module

public import TreeVariation

@[expose] public section


/-!
M07. The six-slot quadratic coefficient and its polarization. Directions
may have nonzero total mass. Normalization is already included in field.
-/

open MeasureTheory Set Filter
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

structure Direction (g : I → ℝ) : Prop where
  meas : Measurable g
  bdd : ∃ B, ∀ x, |g x| ≤ B

variable {g k : I → ℝ} {τ : ℝ} {f : Event}

theorem Direction.linear (hg : Direction g) (hk : Direction k) (t : ℝ) :
    Direction (fun x => g x + t*k x) := by
  obtain ⟨B,hb⟩ := hg.bdd
  obtain ⟨C,hc⟩ := hk.bdd
  refine ⟨hg.meas.add (measurable_const.mul hk.meas), B+|t| * C, ?_⟩
  intro x
  exact (abs_add_le ..).trans (add_le_add (hb _) ((abs_mul t _).trans_le
    (mul_le_mul_of_nonneg_left (hc _) (abs_nonneg _))))

theorem Direction.add (hg : Direction g) (hk : Direction k) : Direction (g+k) := by
  simpa only [one_mul, Pi.add_def] using hg.linear hk 1

def quadratic (τ : ℝ) (f : Event) (g : I → ℝ) :=
  ∫ x, twoSlots g x * field τ f x

def polar (τ : ℝ) (f : Event) (g k : I → ℝ) :=
  (quadratic τ f (g+k) - quadratic τ f g - quadratic τ f k)/2

theorem Best.quadratic_nonpos (h : Best τ f) (hf : MeasurableSet f) (hg : Direction g) :
    quadratic τ f g ≤ 0 := by
  obtain ⟨_,hb⟩ := hg.bdd
  exact (h.variations hf hg.meas hb).2

lemma quadratic_int (τ : ℝ) (hf : MeasurableSet f) (hg : Direction g) :
    Integrable (fun x => twoSlots g x * field τ f x) volume := by
  obtain ⟨B,hb⟩ := hg.bdd
  have hm := hg.meas
  apply (field_int hf τ).bdd_mul
    (show Measurable (twoSlots g) by unfold twoSlots; fun_prop).aestronglyMeasurable (c := 6*B^2)
  filter_upwards with x
  have h₂ (i j : Fin 4) : |g (x i)*g (x j)| ≤ B^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hb _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hb (x i)))
  unfold twoSlots
  rw [Real.norm_eq_abs]
  have h' i j := abs_le.mp (h₂ i j)
  apply abs_le.mpr
  constructor <;> linarith [h' 0 1,h' 0 2,h' 0 3,h' 1 2,h' 1 3,h' 2 3]

lemma quadratic_expand (τ : ℝ) (hf : MeasurableSet f) (hg : Direction g) (hk : Direction k)
    (t : ℝ) : quadratic τ f (fun x => g x+t*k x) =
    quadratic τ f g + 2*t*polar τ f g k + t^2*quadratic τ f k := by
  let Q := fun v : I → ℝ => fun x => twoSlots v x * field τ f x
  have he : Q (fun x => g x+t*k x) = fun x =>
      ((1-t)*Q g x + t*Q (g+k) x) + (t^2-t)*Q k x := by
    funext x
    simp only [Q,twoSlots,Pi.add_apply]
    ring
  have h₁ : Integrable (fun x => (1-t)*Q g x) volume :=
    (quadratic_int τ hf hg).const_mul _
  have h₂ : Integrable (fun x => t*Q (g+k) x) volume :=
    (quadratic_int τ hf (hg.add hk)).const_mul _
  have h₃ : Integrable (fun x => (1-t)*Q g x + t*Q (g+k) x) volume := h₁.add h₂
  have h₄ : Integrable (fun x => (t^2-t)*Q k x) volume :=
    (quadratic_int τ hf hk).const_mul _
  change (∫ x, Q (fun y => g y+t*k y) x) = _
  rw [he, integral_add h₃ h₄, integral_add h₁ h₂]
  simp only [integral_const_mul, polar, quadratic,Q]
  ring

theorem Best.discriminant (h : Best τ f) (hf : MeasurableSet f)
    (hg : Direction g) (hk : Direction k) :
    (polar τ f g k)^2 ≤ quadratic τ f g * quadratic τ f k := by
  have all (t : ℝ) := h.quadratic_nonpos hf (hg.linear hk t)
  simp_rw [quadratic_expand τ hf hg hk] at all
  rcases (h.quadratic_nonpos hf hk).eq_or_lt with he|hl
  · rw [he, mul_zero]
    by_cases hz : polar τ f g k = 0
    · simp [hz]
    have ht := all ((1-quadratic τ f g)/(2*polar τ f g k))
    rw [he,mul_zero,add_zero] at ht
    have hc : 2*((1-quadratic τ f g)/(2*polar τ f g k))*polar τ f g k =
        1-quadratic τ f g := by field_simp
    linarith only [ht,hc]
  · have ht := mul_nonneg_of_nonpos_of_nonpos hl.le (all (-(polar τ f g k)/quadratic τ f k))
    have hc : quadratic τ f k *
        (quadratic τ f g + 2 * (-polar τ f g k / quadratic τ f k) * polar τ f g k +
        (-polar τ f g k / quadratic τ f k)^2 * quadratic τ f k) =
        quadratic τ f g * quadratic τ f k - (polar τ f g k)^2 := by
      field_simp [hl.ne]
      ring
    rw [hc] at ht
    exact sub_nonneg.mp ht

theorem Best.null_direction (h : Best τ f) (hf : MeasurableSet f)
    (hg : Direction g) (hk : Direction k) (hz : quadratic τ f k = 0) :
    polar τ f g k = 0 := by
  have he := h.discriminant hf hg hk
  rw [hz,mul_zero] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))

end Colouring.Tree
#print axioms Colouring.Tree.Best.discriminant
#print axioms Colouring.Tree.Best.null_direction
