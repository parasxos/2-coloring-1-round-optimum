module

public import TreeResetSupport
public import SharpMarginReset
public import TreeDiagonalTrial

@[expose] public section


/-! F05. The shifted low trial at every nonnegative insertion and
price increment, including the specialization for the reset margin. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree
open Collapse
variable {f : Rule} {s : I} {τ σ₀ α ρ : ℝ}

set_option maxHeartbeats 600000 in
theorem Onset.shifted_trial (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hσ : 0 < σ₀) (hgap : Gap f τ σ₀) (hα : 0 ≤ α) (hρ : 0 ≤ ρ) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let D := q-t
    let u := 1-q-t
    let h := t-d
    let c := q-d
    let δ := u*D-(area f-commonArea f);
    -collapseBound f τ σ₀ + (M₀ f τ + ρ*(m f s-M (event f)))*α
      -(τ*d+c*h-ρ*(U f+V f-q*t)+48*gamma*τ^2*ρ^2)*α^2
      +(-τ/3+ρ*u-32*gamma*τ*ρ^3)*α^3-(ρ/3+8*gamma*ρ^4)*α^4
      +(t+α)*(h+ρ*α)*max (α*D-δ) 0 ≤ 0 := by
  have he := reset_support a hs hα hρ
  have hl := improved_loss a hs hσ hgap
  have hm := congrArg (· * (ρ*α)) (a.contact.moments a.pos).1
  dsimp only [Collapse.base,Collapse.q,Collapse.t] at he ⊢
  rw [low_mean a hs] at he
  unfold q t at he
  linarith only [he,hl,hm,a.contact.1]

theorem Onset.price_trial (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hσ : 0 < σ₀) (hgap : Gap f τ σ₀) :
    PriceTrial f τ σ₀ (m f s) :=
  a.shifted_trial hs hσ hgap
    (div_nonneg (sub_nonneg.mpr (show (t f:ℝ) ≤ q f from a.orient)) (by norm_num : (0:ℝ) ≤ 2))
    (by norm_num : (0:ℝ) ≤ 1/2)

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.shifted_trial
#print axioms Colouring.Continuum.Onset.price_trial
