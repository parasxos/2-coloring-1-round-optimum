module

public import StrictKernel

@[expose] public section


/-! Initial one-sided flat interval for the low Hessian argument. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau

structure Low (f : Rule) (s m : I) : Prop where
  term : Terminal f m
  short : s ≤ σ m
  pos : 0 < s
  less : t f < q f
  left : upperCut f < 1-t f
  right : bCut f < q f
  cap : ∀ᵐ x, x < lowerCut f → (upperTrace f x:ℝ) ≤ 1 - t f
  dualCap : ∀ᵐ y, y < lowerCut (flipOuter f) → (upperTrace (flipOuter f) y:ℝ) ≤ 1 - q f
  flat : ∀ᵐ x, x < s → upperTrace f x = lowerCut f
  bound : ∀ᵐ x, x < s → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - upperCut f
  before : ∀ᵐ x : I, (x:ℝ) < bCut f → (upperTrace f x:ℝ) ≤ upperCut f
  after : ∀ᵐ y, lowerCut (flipOuter f) < y →
    upperCut (flipOuter f) ≤ (upperTrace (flipOuter f) y:ℝ)
  small : area f < (q f-bCut f)*u f

def V (f : Rule) (x : I) := (upperTrace (flipOuter f) x:ℝ)-t f

def mixed (f : Rule) (s m : I) := ∃ C : ℝ, ∀ᵐ p : I × I, p.1 < s → m < p.2 →
    F₂ f p.1 p.2 + F₂ f p.2 p.1 + 2*m₁ f p.1 ∈ Icc C (C + bCut f * V f p.1)

end Colouring.Continuum.Hessian
