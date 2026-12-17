module

public import SharpBad
public import TreePriceTrial
public import DiagonalFinal

@[expose] public section


/-!
F01 through F07. The hypotheses needed by the finite cover, still
written in the original coordinates. The rate and absorption work
also on the diagonal. Only a failed conclusion allows us to infer a
strict cut difference before using the shifted-price margin.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Onset
open Colouring.Tree

variable {f : Rule} {τ k : ℝ}

theorem cover_bottom (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let u := 1-q-t
    let K := u+d
    let c := q-d
    let h := t-d
    let M := (u-d)*c*h-d^2*(1-d)
    let A := area f
    let B := area (flipOuter f)
    let E := A+B
    0 ≤ M ∧ M/c ≤ E ∧ E ≤ 2*M/h ∧ E ≤ (M+A*B/K)/h ∧ (M-(q-t)*B)/h ≤ E := by
  intro q t d u K c h M A B E
  obtain ⟨hA,hB,hJ,h1,h2,h3⟩ := a.penalty_bounds
  have hc : 0 < c := sub_pos.mpr a.cuts.2.2.1
  have hh : 0 < h := sub_pos.mpr a.cuts.2.2.2.1
  have hk : 0 < K := by unfold K u q t d; linarith only [a.cuts.2.2.2.2.1,a.lt]
  have hch : h ≤ c := sub_le_sub_right (show t ≤ q from a.orient) d
  have e : M = h*A+c*B-penalty f τ := by
    unfold M u c h A B q t d
    linarith only [a.bottom_eq]
  have hz : penalty f τ ≤ A*B/K := (le_div_iff₀' hk).mpr h3
  have he : h*B ≤ c*B := mul_le_mul_of_nonneg_right hch hB
  have he' : h*A ≤ c*A := mul_le_mul_of_nonneg_right hch hA
  change penalty f τ ≤ h*A at h1
  change penalty f τ ≤ c*B at h2
  unfold E
  refine ⟨?_,(div_le_iff₀ hc).mpr ?_,(le_div_iff₀ hh).mpr ?_,
    (le_div_iff₀ hh).mpr ?_,(div_le_iff₀ hh).mpr ?_⟩
  · linarith only [e,h1,mul_nonneg hc.le (show 0 ≤ B from hB)]
  · linarith only [e,hJ,he']
  · linarith only [e,h1,h2,he]
  · linarith only [e,hz,he]
  · have hh' : q-t = c-h := by unfold c h; ring
    rw [hh']
    linarith only [e,hJ]

theorem cover_rate (a : Onset τ f) (hT : 0 ≤ directionCost f τ) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let K := 1-q-t+d
    let A := area f
    let B := area (flipOuter f)
    let E := A+B
    let X := min E ((1-q-t)*(q-t))
    let r := commonArea f+B
    ∀ σ₀ j : ℝ, 0 < σ₀ → 0 < j → 0 ≤ Sharp.trialGap q t d B σ₀ →
      X/(K*σ₀) < 1+t/K → 0 < Sharp.rateValue q t d E gamma σ₀ j →
      r ≤ 1/Sharp.rateValue q t d E gamma σ₀ j*directionCost f τ := by
  intro q t d K A B E X r σ₀ j hσ hj hgap hx hg
  have hd : 0 < d := sub_pos.mpr a.lt
  let s : I := ⟨d,hd.le,sub_le_self _ a.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  have hk : 0 < K := by unfold K q t; linarith only [a.cuts.2.2.2.2.1,hd]
  have ht : 0 ≤ t := (lowerCut _).2.1
  have hD : 0 ≤ q-t := sub_nonneg.mpr a.orient
  have hE : 0 ≤ E := add_nonneg a.penalty_bounds.1 a.penalty_bounds.2.1
  have hr : 0 ≤ r := add_nonneg a.common_area_bounds.1 a.penalty_bounds.2.1
  have hγ : 0 ≤ gamma := le_trans (by norm_num) (gamma_bounds.1.le.trans gamma_lower)
  have he := a.rate_of_trial hσ hj hγ hT
    (a.diagonal_trial hs hσ hgap (mul_nonneg hj.le hr))
  have hl : max (X/(K*σ₀)-j*d*(q-t)/K) 0 < 1+t/K+j*E/K :=
    max_lt ((sub_le_self _ (by positivity)).trans_lt (hx.trans_le
      (le_add_of_nonneg_right (by positivity)))) (by positivity)
  have hτ : 1-d = τ := sub_sub_cancel 1 τ
  unfold Sharp.rateValue at hg ⊢
  rw [hτ] at hg ⊢
  exact he hl hg

theorem cover_margin (a : Onset τ f) (hk : Sharp.BinaryMinimum gamma k)
    (hb : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k)
    (hn : ¬ ContactConclusion τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let K := 1-q-t+d
    let A := area f
    let B := area (flipOuter f)
    let X := min (A+B) ((1-q-t)*(q-t))
    let r := commonArea f+B
    ∀ σ₀ R Z : ℝ, 0 < σ₀ → 0 ≤ Sharp.trialGap q t d B σ₀ →
      X/(K*σ₀) < 1+t/K → 0 ≤ R → r ≤ R*directionCost f τ →
      directionCost f τ ≤ Z*(q-t)^2 →
      Sharp.resetMargin (1-d) d q t (q-d) (t-d) X gamma R Z (Sharp.baseLoss q t d (A+B) σ₀) ≤ 0 := by
  intro q t d K A B X r σ₀ R Z hσ hgap hx hR hr hu
  let s : I := ⟨d,(sub_pos.mpr a.lt).le,sub_le_self _ a.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  have hD : lowerCut (flipOuter f) < lowerCut f :=
    lt_of_le_of_ne a.orient fun e => hn ⟨e,R,Z,hr,hu⟩
  rw [show 1-d = τ from sub_sub_cancel 1 τ]
  exact a.margin_of_reset hs hk hb hσ hD hR hr hu hgap (a.price_trial hs hσ hgap) hx

end Colouring.Continuum.Onset
#print axioms Colouring.Continuum.Onset.cover_bottom
#print axioms Colouring.Continuum.Onset.cover_rate
#print axioms Colouring.Continuum.Onset.cover_margin
