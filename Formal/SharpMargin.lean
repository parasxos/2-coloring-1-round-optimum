module

public import SharpReset

@[expose] public section


/-! The sign of the final margin whenever the two scalar trials
hold. Support and the loss of the collapsed measure are kept as
separate inputs. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

def PriceTrial (f : Rule) (τ σ₀ mg : ℝ) : Prop :=
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  let d := 1-τ
  let c := q-d
  let h := t-d
  let X₁ := area f-commonArea f
  let M₀ := h*commonArea f+c*area (flipOuter f)-penalty f τ
  let δ := (1-q-t)*(q-t)-X₁
  Sharp.ResetTrial τ d q t c h X₁ gamma (collapseBound f τ σ₀) M₀ (M (event f)) mg δ

variable {f : Rule} {τ k R Z σ₀ mg jg : ℝ}

theorem Onset.margin_of_trials (o : Onset τ f)
    (hk : Sharp.BinaryMinimum gamma k)
    (hBinary : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k)
    (hσ : 0 < σ₀) (hD : lowerCut (flipOuter f) < lowerCut f)
    (hR : 0 ≤ R) (hr : commonArea f + area (flipOuter f) ≤ R*directionCost f τ)
    (hu : directionCost f τ ≤ Z*((lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ))^2)
    (hl : 8*gamma*τ^4-collapseBound f τ σ₀ ≤ τ*(mg-1/3)-jg)
    (hs : ∀ x : ℝ, 0 < x → x*(mg-1/3)-jg ≤ 8*gamma*x^4)
    (hp : PriceTrial f τ σ₀ mg) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let u := 1-q-t
    let K := u+d
    let D := q-t
    let c := q-d
    let h := t-d
    let E := area f+area (flipOuter f)
    let X := min E (u*D)
    let L := 1+t/K
    let ε := X/(K*σ₀)
    let Λ := Sharp.lossFactor L ε
    ε < L → Sharp.resetMargin τ d q t c h X gamma R Z Λ ≤ 0 := by
  intro q t d u K D c h E X L ε Λ hε
  let A := area f
  let B := area (flipOuter f)
  let a := commonArea f
  let r := a+B
  let ζ := u*D-A+B
  let T := directionCost f τ
  let L₀ := collapseBound f τ σ₀
  have hd : 0 < d := sub_pos.mpr o.lt
  have hD' : 0 < D := sub_pos.mpr hD
  have ht : 0 ≤ t := (lowerCut (flipOuter f)).2.1
  have hh : 0 ≤ h := (sub_pos.mpr o.cuts.2.2.2.1).le
  obtain ⟨ha,_,_,hX⟩ := o.common_area_bounds
  obtain ⟨_,hb,_,_,hj,_⟩ := o.penalty_bounds
  have hM : 0 ≤ h*a+c*B-penalty f τ := sub_nonneg.mpr (hj.trans
    (le_add_of_nonneg_left (mul_nonneg hh ha)))
  have hx : A-a ≤ X := le_min (by unfold A a E; linarith only [ha,hb]) hX
  have hΛ : 0 ≤ Λ := div_nonneg (sq_nonneg L)
    (mul_pos (by norm_num) (sub_pos.mpr hε)).le
  have hr' : r ≤ R*Z*D^2 :=
    hr.trans ((mul_le_mul_of_nonneg_left hu hR).trans_eq (mul_assoc _ _ _).symm)
  have he : L₀ ≤ Λ*r^2 :=
    (o.trial_loss hσ (le_refl 0)).1.trans (Sharp.quadratic_loss hε a B)
  have hL : L₀ ≤ Λ*(R*Z*D)^2*D^2 := by
    refine he.trans ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (add_nonneg ha hb) hr' 2) hΛ).trans_eq ?_)
    ring
  have hζ : d*|ζ| ≤ T := o.directional_bound hk hBinary
  have hζ' : ζ ≤ 1/d*Z*D^2 := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hd]
    have h : d*ζ ≤ Z*D^2 := (mul_le_mul_of_nonneg_left (le_abs_self ζ) hd.le).trans (hζ.trans hu)
    linarith only [h]
  have hδ : u*D-(A-a) ≤ (1/d+R)*Z*D^2 := by
    change 0 ≤ B at hb
    unfold r at hr'
    unfold ζ at hζ'
    linarith only [hr',hζ',hb]
  have hγ : 0 ≤ gamma := by linarith only [gamma_lower,gamma_bounds.1]
  have hτ : D/25 < τ := by unfold D q t; linarith only [o.lower,
    (lowerCut f).2.2,(lowerCut (flipOuter f)).2.1]
  have hm := Sharp.mean_shift hγ hD' hτ (o.contact.moments o.pos).1 hl
    (hs _ (sub_pos.mpr hτ)) hL
  exact Sharp.reset_bound hD' ht hh hM hx hL hm hδ hp

#print axioms Onset.margin_of_trials
end Colouring.Continuum
