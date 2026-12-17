module

public import SharpProjectionGap
public import StrictPlateauMissing

@[expose] public section


/-! Geometric and scalar inputs to the terminal-class construction. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

def bCut (f : Rule) : ℝ := 1 - upperCut (flipOuter f)
def aCut (f : Rule) : ℝ := 1 - upperCut f

lemma bCut_box (f : Rule) : 0 ≤ bCut f ∧ bCut f ≤ 1 :=
  ⟨sub_nonneg.mpr (upperCut_box _).2,sub_le_self _ (upperCut_box _).1⟩

def bRank (f : Rule) : I := ⟨bCut f,bCut_box _⟩

structure PositiveProjection (f : Rule) (e X : I) : Prop where
  less : t f < q f
  positive : volume {p | threshold f p = 1} ≠ 0
  orient : t f < aCut f ∧ bCut f < q f
  closed : upperCut f = plateauCut f ∧ upperCut (flipOuter f) = plateauCut (flipOuter f)
  caps : (∀ x : I, x < lowerCut f → (upperTrace f x:ℝ) ≤ 1 - t f) ∧
    (∀ y : I, y < lowerCut (flipOuter f) → (upperTrace (flipOuter f) y:ℝ) ≤ 1 - q f)
  edge : (e:ℝ) < q f - t f/2
  edge_lower : bCut f ≤ (e:ℝ)
  band : ∀ y : I, lowerCut (flipOuter f) < y → y < σ e →
    (upperTrace (flipOuter f) y:ℝ) = upperCut (flipOuter f)
  edge_inv : ∀ y : I, upperCut (flipOuter f) < (y:ℝ) →
    1-(e:ℝ) ≤ inverseTrace (flipOuter f) y
  x_upper : ∀ y : I, y < e → upperTrace f y ≤ X
  x_lower : ∀ x : I, x < X → ∃ y : I, y < e ∧ x < upperTrace f y
  dual_edge : ∀ y : I, y < lowerCut (flipOuter f) →
    q f + bCut f -
      (∫ i in Iio (⟨upperCut (flipOuter f),upperCut_box _⟩ : I),
        max ((upperTrace (flipOuter f) i:ℝ) - upperCut (flipOuter f)) 0) /
      (q f-bCut f) ≤ 1 - (upperTrace (flipOuter f) y:ℝ)
  edge_bound : (e:ℝ) ≤ q f-t f+area (flipOuter f)/(aCut f-t f)
  area_bound : area f < (q f-bCut f)*u f
  j_bound : j f ≤ q f*t f*u f - t f*area f - (q f-area f/u f)*area (flipOuter f)
  total_tail : j f+H f ≤ (t f+bCut f) * (u f*(q f-bCut f) -
    (∫ x in Ioo (bRank f) (lowerCut f), width f x))
  total_bound : j f + H f ≤ u f*(t f+bCut f)*(q f-bCut f) -
    (t f+bCut f)*(q f-bCut f)*area f/q f -
    (q f-bCut f - area f/u f)*area (flipOuter f)

namespace PositiveProjection

variable {f : Rule} {e X : I} (p : PositiveProjection f e X) (h : Selected f)

include p h

theorem b_pos : 0 < bCut f :=
  sub_pos.mpr (upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos p.positive))

theorem r_before (x : I) (hx : (x:ℝ) < bCut f) : (upperTrace f x:ℝ) ≤ upperCut f :=
  (trace_upper_plateau h.meas h.alt h.min (upperCut_lt h.alt p.positive)
    (upperCut_lt (flipOuter_alt h.alt) (flip_plateau_pos p.positive)) hx).trans_eq p.closed.1.symm

theorem r_after (x : I) (hx : bCut f < (x:ℝ)) : upperCut f ≤ (upperTrace f x:ℝ) :=
  (upper_le_plateau f).trans (projection_rank h.meas h.alt h.min p.positive
    ((min_le_right _ _).trans_lt hx))

end PositiveProjection
end Colouring.Continuum
