module

public import SharpProjectionData

@[expose] public section


/-! Bounds at the two plateau projections and at the terminal cut. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

def terminalLength (f : Rule) (X : I) :=
  min (bCut f) (t f-area (flipOuter f)/(u f-((X:ℝ)-q f)))

structure ProjectionEstimates (f : Rule) (e X m : I) : Prop where
  sel : Selected f
  proj : PositiveProjection f e X
  length : 1-(m:ℝ) = terminalLength f X
  low : 1-(m:ℝ) ≤ t f
  above : upperCut (flipOuter f) ≤ (m:ℝ)
  high : m < 1
  Xlow : upperCut f ≤ (X:ℝ)
  Xhigh : (X:ℝ) < 1-t f
  Xgap : (X:ℝ) < upperCut (flipOuter f) - 0.06*u f
  rectangle : ∀ᵐ p : I × I, X < p.1 → upperCut (flipOuter f) < (p.2:ℝ) → threshold f p = 1
  zeros : ∀ᵐ p : I × I, p.1 < σ m → p.2 < e → threshold f p = 0
  bpos : 0 < bCut f
  ratio : 0.16*q f < t f
  bcap : bCut f < 0.608*q f-0.392*t f
  acap : 0.88*u f < aCut f-t f
  leftArea : area f < 0.046*q f*u f
  rightArea : area (flipOuter f) ≤ 0.046*u f*(t f+bCut f)/0.88
  Xcap : ((X:ℝ)-q f)*t f ≤ 0.046*q f*u f
  long : 1-(m:ℝ) < bCut f → 0.67*t f < 1-(m:ℝ)
  short : 1-(m:ℝ) < bCut f → t f < 0.44*q f

end Colouring.Continuum
