module

public import ReflectedTest
public import StrictHalfTrace
public import RemovalBounds

@[expose] public section


/-! C09 to C11, C07, C08, C14a and B01. The high-rectangle condition
is local to a single first contact. The trial need not be monotone. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def HighRectangle (s : I) (f : Rule) : Prop :=
  ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
    lowerCut f < p.2.2 → f p = true

variable {f : Rule} {s : I} {τ : ℝ}

theorem Onset.low_class (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (h : HighRectangle s f) :
    Removal.Flat f s ∧ Removal.Flat (flipOuter f) s :=
  half_flat a hs (a.test hs h)

theorem Onset.bounds_of_high (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (h : HighRectangle s f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    12/137 < d ∧ 0.242 < t ∧ q < 0.518 ∧ (q+t)/2 < 0.426 ∧
    (d ≤ 0.09845 → 0.262 < t) ∧ gamma ≤ 310405/50937984 ∧
    ∃ k, Sharp.BinaryMinimum gamma k := by
  obtain ⟨hl,hr⟩ := a.low_class hs h
  exact a.bounds_of_flat hs hl hr

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.low_class
#print axioms Colouring.Continuum.Onset.bounds_of_high
