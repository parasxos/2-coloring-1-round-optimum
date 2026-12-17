module

public import Raw

@[expose] public section


open MeasureTheory Set Filter
open scoped unitInterval ENNReal Topology
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def power₃ (w : I → ℝ) (p : Triple) := w p.1 * (w p.2.1 * w p.2.2)

variable {g : Event} {τ : ℝ}

theorem density_support (hg : MeasurableSet g) (ht : 0 < τ)
    {w : I → ℝ} (hw : Measurable w) (h₀ : ∀ x, 0 ≤ w x)
    {B : ℝ} (hB : ∀ x, w x ≤ B) (hL : 0 < ∫ i, w i) :
    τ * (∫ p, power₃ w p * g.indicator (1 : Triple → ℝ) p) -
      (∫ p, power₄ w p * (both g).indicator (1 : Tree.Quad → ℝ) p) ≤
      τ*(∫ i, w i)^3/3 + 8*gamma*τ^4 := by
  let v := fun x => ENNReal.ofReal (w x)
  have hv : Measurable v := hw.ennreal_ofReal
  let μ := volume.withDensity v
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity (ne_of_lt <|
    lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal B)
      (fun x => ENNReal.ofReal_le_ofReal (hB x))) (by simp))
  have hl : μ.real univ = ∫ i, w i := by
    rw [← integral_indicator_one MeasurableSet.univ]
    unfold μ
    rw [integral_withDensity_eq_integral_toReal_smul hv (by filter_upwards with x; unfold v; finiteness)]
    simp [v, ENNReal.toReal_ofReal (h₀ _), smul_eq_mul]
  have hi := raw_support hg μ ht (hl.symm ▸ hL)
  rw [hl,← integral_indicator_one hg,← integral_indicator_one (both_meas hg)] at hi
  unfold law₄ law₃ μ at hi
  rw [prod_withDensity hv hv,prod_withDensity hv (by fun_prop),prod_withDensity hv (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (by filter_upwards with x; unfold v; finiteness),
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (by filter_upwards with x; unfold v; finiteness)] at hi
  simp only [v, ENNReal.toReal_mul, ENNReal.toReal_ofReal (h₀ _),smul_eq_mul] at hi
  exact hi

theorem signed_support (hg : MeasurableSet g) (ht : 0 < τ)
    {b : I → ℝ} (hb : Measurable b) {B : ℝ} (hB : ∀ x, |b x| ≤ B) :
    ∀ᶠ e : ℝ in 𝓝 0,
    τ * (∫ p, power₃ (weight b e) p * g.indicator (1 : Triple → ℝ) p) -
      (∫ p, power₄ (weight b e) p * (both g).indicator (1 : Tree.Quad → ℝ) p) ≤
      τ*(1+e*(∫ i,b i))^3/3 + 8*gamma*τ^4 := by
  have hi : Integrable b volume := Integrable.of_bound hb.aestronglyMeasurable B
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hB x)
  have hl : Tendsto (fun e : ℝ => |e| * B) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun e : ℝ => e) (𝓝 0) (𝓝 0)).abs.mul_const B)
  have hp : ∀ᶠ e : ℝ in 𝓝 0, 0 < 1+e*(∫ i,b i) :=
    (show Continuous (fun e : ℝ => 1+e*(∫ i,b i)) by fun_prop).continuousAt.eventually
      (lt_mem_nhds (by norm_num))
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one),hp] with e he he'
  have hn x := (abs_mul e (b x)).trans_le
    ((mul_le_mul_of_nonneg_left (hB x) (abs_nonneg e)).trans he.le)
  have eq : (∫ i, weight b e i) = 1+e*(∫ i,b i) := by
    unfold weight
    rw [integral_add (integrable_const _) (hi.const_mul e),integral_const_mul,
      integral_const,probReal_univ,one_smul]
  rw [← eq] at he' ⊢
  exact density_support hg ht (measurable_const.add (measurable_const.mul hb))
    (fun x => by unfold weight; linarith [(abs_le.mp (hn x)).1])
    (B := 2) (fun x => by unfold weight; linarith [(abs_le.mp (hn x)).2]) he'

end Colouring.Continuum
#print axioms Colouring.Continuum.signed_support
