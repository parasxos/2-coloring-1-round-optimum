module

public import SharpMargin
public import TreeCollapseLoss

@[expose] public section


/-! Insert the actual collapsed law and the supporting polynomial
at every positive shifted price into the final margin calculation. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ k R Z σ₀ : ℝ} {s : I}

theorem Onset.margin_of_reset (o : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (hk : Sharp.BinaryMinimum gamma k)
    (hBinary : completedIidOptimum (volume : Measure I) = Sharp.binary gamma k)
    (hσ : 0 < σ₀) (hD : lowerCut (flipOuter f) < lowerCut f)
    (hR : 0 ≤ R) (hr : commonArea f + area (flipOuter f) ≤ R*directionCost f τ)
    (hu : directionCost f τ ≤ Z*((lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ))^2)
    (hgap : Collapse.Gap f τ σ₀)
    (hp : PriceTrial f τ σ₀ (Collapse.m f s)) :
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
  refine o.margin_of_trials (jg := Collapse.j f s) hk hBinary hσ hD hR hr hu ?_ ?_ hp
  · have hl := Collapse.improved_loss o hs hσ hgap
    linarith only [hl,o.contact.1]
  · intro x hx
    linarith only [Collapse.shift_price o hs hx]

#print axioms Onset.margin_of_reset
end Colouring.Continuum
