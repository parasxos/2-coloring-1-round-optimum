module

public import TreeCollapseBonus
public import SharpTrialLoss
public import RawDensity

@[expose] public section


/-!
F03, alt-contact (1). Loss from resampling the smaller cut inside
the initial class. Both bounds concern the same changed measure and
the same original decisions, and the second uses the explicit gap.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ σ₀ : ℝ}

lemma simple_square (a : Onset τ f) :
    baseline f τ - commonArea f * area (flipOuter f) ≤ square (t f) (t f) (edge τ f) := by
  rw [← ordinary_square a]
  apply setIntegral_mono_on_ae (ordinary_int a.meas a.alt τ).integrableOn
    (bedge a.meas τ).int.integrableOn (rect_meas _ _)
  filter_upwards [edge_trial a] with p hp
  intro h
  have hn : 0 ≤ bonus f τ p.1 p.2 := integral_nonneg fun _ => le_max_right _ _
  exact (le_add_of_nonneg_right hn).trans (hp h.1 h.2)

lemma improved_square (a : Onset τ f) (hσ : 0 < σ₀) (hgap : Gap f τ σ₀) :
    baseline f τ - commonArea f * area (flipOuter f) +
      ((t f:ℝ) - area (flipOuter f)/σ₀)*extraPenalty f τ ≤ square (t f) (t f) (edge τ f) := by
  let G := fun p : I × I => extra f τ p.1 * keep f σ₀ p.2
  have ig : Integrable G volume := (extra_int a.meas a.alt τ).mul_prod (keep_int a.meas a.alt σ₀)
  have he : square (t f) (t f) G = ((t f:ℝ) - area (flipOuter f)/σ₀)*extraPenalty f τ := by
    unfold square G rect
    rw [Measure.volume_eq_prod,setIntegral_prod_mul (extra f τ) (keep f σ₀),
      keep_mass a.meas a.alt,mul_comm]
    rfl
  rw [← ordinary_square a,← he]
  unfold square
  rw [← integral_add (ordinary_int a.meas a.alt τ).integrableOn ig.integrableOn]
  apply setIntegral_mono_on_ae ((ordinary_int a.meas a.alt τ).add ig).integrableOn
    (bedge a.meas τ).int.integrableOn (rect_meas _ _)
  filter_upwards [edge_trial a,bonus_bound a hσ hgap] with p hp hb
  intro h
  exact (add_le_add_right (hb h.1 h.2) _).trans (hp h.1 h.2)

def m (f : Rule) (s : I) := ∫ p, power₃ (W (shift s (t f))) p * bits f p
def j (f : Rule) (s : I) := ∫ p, power₄ (W (shift s (t f))) p * coll f p

lemma changed_mass (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    (∫ i, W (shift s (t f)) i) = 1 := by
  unfold W
  rw [integral_add (integrable_const _) (bshift s _).int,shift_zero (s_pos a hs),
    integral_const,probReal_univ,one_smul,add_zero]

lemma score_change (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    changeScore f τ s = τ*m f s-j f s - (τ*M (event f)-J (event f)) := by
  let g := shift s (t f)
  let c := τ*M (event f)-J (event f)
  have hg : Bounded g := bshift _ _
  have hw : (∫ i, W g i) = 1 := changed_mass a hs
  have hp := bpower hg
  have hi : (∫ p, power₄ (W g) p) = 1 := by
    change (∫ p : Tree.Quad, W g p.1*density g p.2) = 1
    rw [Measure.volume_eq_prod,integral_prod_mul (W g) (density g),hw,one_mul]
    unfold density
    rw [Measure.volume_eq_prod,integral_prod_mul (W g) (fun p : I × I => W g p.1 * W g p.2),
      hw,one_mul,Measure.volume_eq_prod,integral_prod_mul (W g) (W g),hw,one_mul]
  let F := fun x => density g x * bits f x
  have iF : Bounded F := (bdensity hg).mul (bbits a.meas)
  have hj : (∫ p : Tree.Quad, W g p.1*F p.2) = m f s := by
    rw [Measure.volume_eq_prod,integral_prod_mul (W g) F,hw,one_mul]
    rfl
  have e (p : Tree.Quad) :
      power₄ (W (shift s (t f))) p * payoff τ (event f) p =
      τ*(W g p.1*F p.2) - power₄ (W g) p * coll f p - c*power₄ (W g) p := by
    rw [centered a.meas]
    unfold F g c power₄ density
    ring
  have i₁ : Bounded (fun p : Tree.Quad => τ*(W g p.1*F p.2)) :=
    (Bounded.const τ).mul (((bW hg).comp measurable_fst).mul (iF.comp measurable_snd))
  have i₂ := hp.mul (bcoll a.meas)
  unfold changeScore
  simp_rw [e]
  rw [integral_sub (i₁.sub i₂).int (hp.int.const_mul c),integral_sub i₁.int i₂.int,
    integral_const_mul,integral_const_mul,hi,mul_one,hj]
  rfl

theorem simple_loss (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    τ*M (event f)-J (event f) - (τ*m f s-j f s) ≤
      commonArea f*area (flipOuter f)+(t f:ℝ)*penalty f τ := by
  linarith only [simple_square a,score_change a hs,reduction a hs]

theorem improved_loss (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (hσ : 0 < σ₀) (hgap : Gap f τ σ₀) :
    τ*M (event f)-J (event f) - (τ*m f s-j f s) ≤ collapseBound f τ σ₀ := by
  have e := reduction a hs
  rw [a.split_penalty] at e
  change _ ≤ commonArea f*area (flipOuter f)+(t f:ℝ)*commonPenalty f τ +
    area (flipOuter f)/σ₀*extraPenalty f τ
  linarith only [e,score_change a hs,improved_square a hσ hgap]

theorem shift_price (a : Onset τ f) (hs : (s:ℝ) = 1-τ) {T : ℝ} (hT : 0 < T) :
    T*m f s - j f s ≤ T/3+8*gamma*T^4 := by
  obtain ⟨B,hB⟩ := (bW (bshift s (t f))).bound
  have hl := changed_mass a hs
  have h := density_support (event_meas a.meas) hT (bW (bshift s (t f))).meas
    (shift_nonneg (t_above a hs).le) (B:=B) (fun x => (le_abs_self _).trans (hB x))
    (hl.trans_gt zero_lt_one)
  have he : (both (event f)).indicator (1 : Tree.Quad → ℝ) = coll f := by
    funext p
    by_cases h : left p ∈ event f <;> by_cases e : p.2 ∈ event f <;>
      simp [bits,both,coll,indicator,h,e]
  rw [he,hl,one_pow,mul_one] at h
  exact h

end Colouring.Continuum.Collapse

#print axioms Colouring.Continuum.Collapse.simple_loss
#print axioms Colouring.Continuum.Collapse.improved_loss
#print axioms Colouring.Continuum.Collapse.shift_price
