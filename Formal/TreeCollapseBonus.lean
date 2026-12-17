module

public import TreeCollapseTrial
public import SharpEtaSpectator

@[expose] public section


/-! F03. Pay for the exceptional low inputs by integrating a signed
lower bound on the indicator of the unexceptional set. No monotonicity
of the trial rule is needed. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {τ σ₀ : ℝ}

def Gap (f : Rule) (τ σ₀ : ℝ) :=
  let d := 1-τ
  let h := (t f:ℝ)-d
  let c := (q f:ℝ)-d
  0 ≤ d*h-(q f:ℝ)*area (flipOuter f)/d-c*σ₀-(max (σ₀-((q f:ℝ)-t f)) 0)^2/4

def extra (f : Rule) (τ : ℝ) (x : I) := ∫ z in Ico (t f) (q f), penFn f τ (x,z)
def keep (f : Rule) (σ₀ : ℝ) (y : I) := 1-width (flipOuter f) y / σ₀

lemma extra_int (hf : Measurable f) (ha : Alternating f) (τ : ℝ) :
    Integrable (extra f τ) volume := by
  have h : Integrable (penFn f τ)
      ((volume : Measure I).prod (volume.restrict (Ico (t f) (q f)))) :=
    (pen_int hf ha τ).mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
  exact h.integral_prod_left

lemma keep_int (hf : Measurable f) (ha : Alternating f) (σ₀ : ℝ) :
    Integrable (keep f σ₀) volume :=
  (integrable_const 1).sub ((width_int (flipOuter_meas hf) (flipOuter_alt ha)).div_const _)

lemma keep_mass (hf : Measurable f) (ha : Alternating f) (σ₀ : ℝ) :
    (∫ y in Iio (t f), keep f σ₀ y) = (t f:ℝ) - area (flipOuter f)/σ₀ := by
  unfold keep
  have hi := width_int (flipOuter_meas hf) (flipOuter_alt ha)
  rw [integral_sub (integrable_const _) (hi.div_const σ₀).integrableOn,integral_div,
    setIntegral_const,massIio,smul_eq_mul,mul_one]
  rfl

lemma pen_row_int (hf : Measurable f) (ha : Alternating f) (τ : ℝ) (x : I) :
    Integrable (fun z => penFn f τ (x,z)) volume :=
  (((integrable_const τ).sub (wL_int hf ha)).sub (integrable_const (wR f x))).sup (integrable_const 0)

lemma bonus_bound (a : Onset τ f) (hσ : 0 < σ₀) (hgap : Gap f τ σ₀) :
    ∀ᵐ p : I × I, p.1 < t f → p.2 < t f →
      extra f τ p.1 * keep f σ₀ p.2 ≤ bonus f τ p.1 p.2 := by
  have he := a.extra_spectator hσ hgap
  rw [Measure.volume_eq_prod] at he
  filter_upwards [
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae a.inner_caps.2,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (Measure.ae_ae_of_ae_prod he)] with p hx hy
  intro hl hr
  have hc : keep f σ₀ p.2 ≤ 1 :=
    sub_le_self _ (div_nonneg (a.widths.2.1 _) hσ.le)
  unfold extra bonus
  rw [← integral_mul_const]
  refine setIntegral_mono_on_ae
    ((pen_row_int a.meas a.alt τ p.1).mul_const _).integrableOn
    (merit_int a.meas τ p.1 p.2).integrableOn measurableSet_Ico ?_
  filter_upwards [hy] with z hz
  intro hz'
  have hn : 0 ≤ penFn f τ (p.1,z) := le_max_right _ _
  have hn' : 0 ≤ merit f τ p.1 p.2 z := le_max_right _ _
  by_cases hg : width (flipOuter f) p.2 ≤ σ₀
  · apply (mul_le_of_le_one_right hn hc).trans
    by_cases hw : 0 < width f z
    · have hY : Y f (p.2,z) = wL f z := hz hr hz'.1 hz'.2 hw hg
      rw [merit,hY,penFn,sub_right_comm]
    have hx' := hx hl
    unfold width at hw hx'
    have h₀ : τ-wL f z-wR f p.1 ≤ 0 := by
      rw [wR_eq]
      linarith only [hx',hw,a.lt]
    rw [penFn,max_eq_right h₀]
    exact hn'
  have hneg : keep f σ₀ p.2 ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ hσ).mpr (by rw [one_mul]; exact le_of_not_ge hg))
  exact (mul_nonpos_of_nonneg_of_nonpos hn hneg).trans hn'

lemma ordinary_square (a : Onset τ f) :
    square (t f) (t f) (Function.uncurry (ordinary f τ)) =
      baseline f τ - commonArea f * area (flipOuter f) := by
  let r := t f
  let c := (q f:ℝ) - (1-τ)
  let h := (t f:ℝ) - (1-τ)
  let V := width (flipOuter f)
  let R := width f
  have hv := width_int (flipOuter_meas a.meas) (flipOuter_alt a.alt)
  have hr := width_int a.meas a.alt
  have i₁ : Integrable (fun p : I × I => c*V p.1) volume := (hv.comp_fst volume).const_mul c
  have i₂ : Integrable (fun p : I × I => h*R p.2) volume := (hr.comp_snd volume).const_mul h
  have i₃ : Integrable (fun p : I × I => base f τ - c*V p.1) volume :=
    (integrable_const _).sub i₁
  have i₄ : Integrable (fun p : I × I => base f τ - c*V p.1 - h*R p.2) volume := i₃.sub i₂
  have i₅ : Integrable (fun p : I × I => V p.1*R p.2) volume := hv.mul_prod hr
  change (∫ p in Iio r ×ˢ Iio r, base f τ - c*V p.1 - h*R p.2 - V p.1*R p.2) = _
  rw [integral_sub i₄.integrableOn i₅.integrableOn,integral_sub i₃.integrableOn i₂.integrableOn,
    integral_sub (integrable_const _) i₁.integrableOn,setIntegral_const,Tree.vprod,smul_eq_mul,
    massIio,integral_const_mul,integral_const_mul,Measure.volume_eq_prod,setIntegral_prod_mul V R,
    setIntegral_prod (fun p : I × I => V p.1) (hv.comp_fst volume).integrableOn,
    setIntegral_prod (fun p : I × I => R p.2) (hr.comp_snd volume).integrableOn]
  simp_rw [setIntegral_const,smul_eq_mul,massIio]
  rw [integral_const_mul]
  change _ = (r:ℝ)^2*base f τ - (r:ℝ)*c*(∫ i in Iio r, V i)
    - (r:ℝ)*h*(∫ i in Iio r, R i) - (∫ i in Iio r, R i)*(∫ i in Iio r, V i)
  ring

lemma ordinary_int (hf : Measurable f) (ha : Alternating f) (τ : ℝ) :
    Integrable (Function.uncurry (ordinary f τ)) volume := by
  have h₁ := width_int (flipOuter_meas hf) (flipOuter_alt ha)
  have h₂ := width_int hf ha
  exact (((integrable_const _).sub ((h₁.comp_fst volume).const_mul _)).sub
    ((h₂.comp_snd volume).const_mul _)).sub (h₁.mul_prod h₂)

end Colouring.Continuum.Collapse
