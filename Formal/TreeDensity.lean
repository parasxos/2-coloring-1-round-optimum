module

public import Moments
public import StrictTransport

@[expose] public section


/-!
M04/M07. Homogeneous objective on four independent slots. In the first
term the unused first slot is essential. It is the mass multiplier.
-/

open MeasureTheory Set Filter
open scoped unitInterval ENNReal Topology

noncomputable section
namespace Colouring.Tree

def Best (τ : ℝ) (f : Event) : Prop :=
  ∀ g : Event, MeasurableSet g → τ*M g-J g ≤ τ*M f-J f

def payoff (τ : ℝ) (f : Event) (p : Quad) : ℝ :=
  τ*(univ ×ˢ f).indicator (1 : Quad → ℝ) p -
  (both f).indicator (1 : Quad → ℝ) p - (τ*M f-J f)

abbrev law₃ (μ : Measure I) := μ.prod (μ.prod μ)
abbrev law₄ (μ : Measure I) := μ.prod (law₃ μ)

variable {f : Event} {τ : ℝ}

theorem payoff_int (hf : MeasurableSet f) (τ : ℝ) : Integrable (payoff τ f) volume :=
  ((((integrable_const 1).indicator (MeasurableSet.univ.prod hf)).const_mul τ).sub
    ((integrable_const 1).indicator (both_meas hf))).sub (integrable_const _)

theorem payoff_meas (hf : MeasurableSet f) (τ : ℝ) : Measurable (payoff τ f) :=
  ((measurable_const.mul (measurable_const.indicator (MeasurableSet.univ.prod hf))).sub
    (measurable_const.indicator (both_meas hf))).sub measurable_const

theorem payoff_integral (hf : MeasurableSet f) (τ : ℝ) (μ : Measure I)
    [IsProbabilityMeasure μ] :
    (∫ p, payoff τ f p ∂law₄ μ) =
      τ*(law₃ μ).real f - (law₄ μ).real (both f) - (τ*M f-J f) := by
  have ha : MeasurableSet ((univ : Set I) ×ˢ f) := MeasurableSet.univ.prod hf
  have h₁ : Integrable ((univ ×ˢ f).indicator (1 : Quad → ℝ)) (law₄ μ) :=
    (integrable_const 1).indicator ha
  have h₂ : Integrable ((both f).indicator (1 : Quad → ℝ)) (law₄ μ) :=
    (integrable_const 1).indicator (both_meas hf)
  unfold payoff
  have h₃ : Integrable (fun p => τ*(univ ×ˢ f).indicator (1 : Quad → ℝ) p -
      (both f).indicator (1 : Quad → ℝ) p) (law₄ μ) := (h₁.const_mul τ).sub h₂
  rw [integral_sub h₃ (integrable_const (τ*M f-J f)),
    integral_sub (h₁.const_mul τ) h₂, integral_const_mul, integral_indicator_one ha,
    integral_indicator_one (both_meas hf), integral_const, probReal_univ, one_smul,
    law₄, measureReal_prod_prod, probReal_univ, one_mul]

theorem payoff_zero (hf : MeasurableSet f) (τ : ℝ) :
    (∫ p, payoff τ f p) = 0 := by
  change (∫ p, payoff τ f p ∂law₄ volume) = 0
  rw [payoff_integral hf τ]
  exact sub_self _

theorem Best.probability (h : Best τ f) (hf : MeasurableSet f)
    (μ : Measure I) [IsProbabilityMeasure μ] :
    (∫ p, payoff τ f p ∂law₄ μ) ≤ 0 := by
  obtain ⟨g,hg⟩ := Continuum.iid_decoder μ
  have h₃ := hg.prod (hg.prod hg)
  have h₄ := hg.prod h₃
  let G := Prod.map g (Prod.map g g) ⁻¹' f
  have he : both G = Prod.map g (Prod.map g (Prod.map g g)) ⁻¹' both f := by
    ext x; rfl
  have hm : M G = (law₃ μ).real f := h₃.measureReal_preimage hf.nullMeasurableSet
  have hj : J G = (law₄ μ).real (both f) := by
    rw [J,he]
    exact h₄.measureReal_preimage (both_meas hf).nullMeasurableSet
  rw [payoff_integral hf τ μ, ← hm, ← hj]
  exact sub_nonpos.mpr (h G (hf.preimage h₃.measurable))

theorem Best.finite (h : Best τ f) (hf : MeasurableSet f)
    (μ : Measure I) [IsFiniteMeasure μ] :
    (∫ p, payoff τ f p ∂law₄ μ) ≤ 0 := by
  by_cases hz : μ univ = 0
  · have hμ : μ = 0 := Measure.measure_univ_eq_zero.mp hz
    simp [hμ,law₄]
  let a := (μ univ)⁻¹
  have ha : 0 < a.toReal := ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr (measure_ne_top μ _))
    (ENNReal.inv_ne_top.mpr hz)
  have : IsProbabilityMeasure (a • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hz (measure_ne_top μ _)⟩
  have hi := h.probability hf (a • μ)
  unfold law₄ law₃ at *
  simp only [Measure.prod_smul_left, Measure.prod_smul_right, integral_smul_measure,
    smul_eq_mul] at hi
  by_contra! h'
  exact hi.not_gt (by positivity)

def weight (h : I → ℝ) (t : ℝ) (x : I) := 1+t*h x
def power₄ (g : I → ℝ) (p : Quad) := g p.1 * (g p.2.1 * (g p.2.2.1 * g p.2.2.2))

theorem Best.weighted (h : Best τ f) (hf : MeasurableSet f)
    {g : I → ℝ} (hg : Measurable g) (hg₀ : ∀ x, 0 ≤ g x)
    {B : ℝ} (hg' : ∀ x, g x ≤ B) :
    (∫ p, power₄ g p * payoff τ f p) ≤ 0 := by
  let w := fun x => ENNReal.ofReal (g x)
  have hw : Measurable w := hg.ennreal_ofReal
  let μ := volume.withDensity w
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity (ne_of_lt <|
    lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal B)
      (fun x => ENNReal.ofReal_le_ofReal (hg' x))) (by simp))
  have hi := h.finite hf μ
  unfold law₄ law₃ μ at hi
  rw [prod_withDensity hw hw, prod_withDensity hw (by fun_prop),
    prod_withDensity hw (by fun_prop), integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (by filter_upwards with x; unfold w; finiteness)] at hi
  simp only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hg₀ _), smul_eq_mul] at hi
  exact hi

theorem Best.local (h : Best τ f) (hf : MeasurableSet f)
    {g : I → ℝ} (hg : Measurable g) {B : ℝ} (hg' : ∀ x, |g x| ≤ B) :
    ∀ᶠ t : ℝ in 𝓝 0, (∫ p, power₄ (weight g t) p * payoff τ f p) ≤ 0 := by
  have hl : Tendsto (fun t : ℝ => |t| * B) (𝓝 0) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0)).abs.mul_const B)
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with t ht
  have hn x := (abs_mul t (g x)).trans_le
    ((mul_le_mul_of_nonneg_left (hg' x) (abs_nonneg t)).trans ht.le)
  exact h.weighted hf (measurable_const.add (measurable_const.mul hg))
    (fun x => by unfold weight; linarith [(abs_le.mp (hn x)).1])
    (B := 2) (fun x => by unfold weight; linarith [(abs_le.mp (hn x)).2])

end Colouring.Tree
