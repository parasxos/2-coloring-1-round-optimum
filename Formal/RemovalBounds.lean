module

public import RemovalScore
public import TreeExclusion

@[expose] public section


open MeasureTheory
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

theorem Onset.bounds_of_flat {τ : ℝ} {f : Rule} (a : Onset τ f) {s : I}
    (hs : (s:ℝ) = 1-τ) (hL : Removal.Flat f s) (hR : Removal.Flat (flipOuter f) s) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    12/137 < d ∧ 0.242 < t ∧ q < 0.518 ∧ (q+t)/2 < 0.426 ∧
    (d ≤ 0.09845 → 0.262 < t) ∧ gamma ≤ 310405/50937984 ∧
    ∃ k, Sharp.BinaryMinimum gamma k :=
  Sharp.contact_bounds (by linarith [a.upper]) a.strict_price.le a.orient a.balance
    (Removal.deletion a hs hL hR)

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.bounds_of_flat
