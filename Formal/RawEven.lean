module

public import RawDensity

@[expose] public section


/-! Adding opposite perturbations cancels every odd-degree term.
The quartic term vanishes by the exterior product exclusion. -/
open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

private lemma even_integral {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    {S : Set X} (hs : MeasurableSet S) {A B C : X → ℝ} (e : ℝ)
    (ha : Integrable A volume) (hb : Integrable B volume) (hc : Integrable C volume)
    (he : ∀ᵐ p : X, p ∈ S → A p + B p = 2+2*e^2*C p) :
    (∫ p, A p*S.indicator (1 : X → ℝ) p)+(∫ p, B p*S.indicator (1 : X → ℝ) p) =
      2*volume.real S+2*e^2*(∫ p, C p*S.indicator (1 : X → ℝ) p) := by
  have eq (g : X → ℝ) : (fun p => g p*S.indicator (1 : X → ℝ) p) = S.indicator g := by
    funext p
    by_cases h : p ∈ S <;> simp [h]
  rw [eq A,eq B,eq C,← integral_add (ha.indicator hs) (hb.indicator hs),
    ← integral_indicator_one hs,← integral_const_mul,← integral_const_mul,
    ← integral_add (((show Integrable (1 : X → ℝ) volume from integrable_const (1:ℝ)).indicator hs).const_mul _) ((hc.indicator hs).const_mul _)]
  apply integral_congr_ae
  filter_upwards [he] with p hp
  by_cases h : p ∈ S
  · simpa [h] using hp h
  · simp [h]

private lemma B_mul {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    {g : X → ℝ} (hg : Measurable g) {N : ℝ} (hn : ∀ p, |g p| ≤ N) :
    Integrable g volume :=
  Integrable.of_bound hg.aestronglyMeasurable N
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hn x)

variable {b : I → ℝ} {B : ℝ} {g : Event} {s : I} {τ : ℝ}

private lemma w_bound (hB : ∀ i, |b i| ≤ B) (e : ℝ) (i : I) :
    |weight b e i| ≤ 1+|e| * B := by
  unfold weight
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_one]
  gcongr
  exact hB i

private lemma prod_bound {A : ℝ} {w : I → ℝ} (h : ∀ i, |w i| ≤ A) (p : Triple) :
    |power₃ w p| ≤ A*(A*A) := by
  rw [power₃,abs_mul,abs_mul]
  have hp := (abs_nonneg _).trans (h p.1)
  gcongr <;> exact h _

private lemma int₃ (hb : Measurable b) (hB : ∀ i, |b i| ≤ B) (e : ℝ) :
    Integrable (power₃ (weight b e)) volume :=
  B_mul (by unfold power₃ weight; fun_prop) (prod_bound (w_bound hB e))

private lemma int₄ (hb : Measurable b) (hB : ∀ i, |b i| ≤ B) (e : ℝ) :
    Integrable (power₄ (weight b e)) volume := by
  let A := 1+|e| * B
  apply B_mul (by unfold power₄ weight; fun_prop) (N := A*(A*(A*A)))
  intro p
  change |weight b e p.1 * power₃ (weight b e) p.2| ≤ _
  rw [abs_mul]
  exact mul_le_mul (w_bound hB e _) (prod_bound (w_bound hB e) _) (abs_nonneg _)
    ((abs_nonneg _).trans (w_bound hB e p.1))

private lemma int_pair {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    (hb : Measurable b) (hB : ∀ i, |b i| ≤ B) {u v : X → I} (hu : Measurable u)
    (hv : Measurable v) : Integrable (fun p => b (u p)*b (v p)) volume := by
  apply B_mul ((hb.comp hu).mul (hb.comp hv)) (N := B*B)
  intro x
  change |b (u x) * b (v x)| ≤ B*B
  rw [abs_mul]
  exact mul_le_mul (hB _) (hB _) (abs_nonneg _) ((abs_nonneg _).trans (hB (u x)))

theorem even_mean (hg : MeasurableSet g)
    (hzero : ∀ᵐ p : Triple, p.1 < s → p.2.2 < s → p ∉ g)
    (hb : Measurable b) (hB : ∀ i, |b i| ≤ B) (h₀ : ∀ i, s ≤ i → b i = 0) (e : ℝ) :
    (∫ p, power₃ (weight b e) p*g.indicator (1 : Triple → ℝ) p) +
    (∫ p, power₃ (weight b (-e)) p*g.indicator (1 : Triple → ℝ) p) =
      2*M g+2*e^2*(∫ p : Triple, (b p.1*b p.2.1 + b p.2.1*b p.2.2)*g.indicator 1 p) := by
  apply even_integral hg e (int₃ hb hB e) (int₃ hb hB (-e))
  · exact (int_pair hb hB measurable_fst measurable_snd.fst).add
      (int_pair hb hB measurable_snd.fst measurable_snd.snd)
  filter_upwards [hzero] with p hp
  intro hi
  have h : b p.1 = 0 ∨ b p.2.2 = 0 := by
    by_cases hf : s ≤ p.1
    · exact Or.inl (h₀ _ hf)
    exact Or.inr (h₀ _ (le_of_not_gt (fun hl => hp (lt_of_not_ge hf) hl hi)))
  rcases h with h|h <;> simp only [power₃,weight,h] <;> ring

theorem even_joint (hg : MeasurableSet g)
    (hzero : ∀ᵐ p : Tree.Quad, p.1 < s ∨ p.2.2.2 < s → p ∉ both g)
    (hb : Measurable b) (hB : ∀ i, |b i| ≤ B) (h₀ : ∀ i, s ≤ i → b i = 0) (e : ℝ) :
    (∫ p, power₄ (weight b e) p*(both g).indicator (1 : Tree.Quad → ℝ) p) +
    (∫ p, power₄ (weight b (-e)) p*(both g).indicator (1 : Tree.Quad → ℝ) p) =
      2*J g+2*e^2*(∫ p : Tree.Quad, (b p.2.1*b p.2.2.1)*(both g).indicator 1 p) := by
  apply even_integral (both_meas hg) e (int₄ hb hB e) (int₄ hb hB (-e))
  · exact int_pair hb hB measurable_snd.fst measurable_snd.snd.fst
  filter_upwards [hzero] with p hp
  intro hi
  have hl := h₀ p.1 (le_of_not_gt (fun h => hp (.inl h) hi))
  have hr := h₀ p.2.2.2 (le_of_not_gt (fun h => hp (.inr h) hi))
  simp only [power₄,weight,hl,hr]
  ring

end Colouring.Continuum
