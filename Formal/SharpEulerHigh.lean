module

public import SharpEulerSides

@[expose] public section


/-! R10. A uniform high-column bound retaining the incoming trace
charge and the term due to omitted interior choices. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


include a b c
theorem high_column (hd:2*Large.gap g ≤ β g l) :
    ∀ᵐ v : Pair,v.1∈J g l \ Arms.H g l (β g l) → v.2∈Strip.band g →
      column g h l v ≤ (height g l+Large.gap g)*β g l +
        (∫ x in Arms.H g l (height g l+Large.gap g),R g l x) -
          Euler.rawEll (Large.gap g) (height g l) (β g l)*w g l v.1 := by
  filter_upwards [no_band a b c,positive_B a b c] with v hv hb hy hξ
  have hw := outX_bounds g c.blocks.meas a.term.sel v
  rcases hw.1.eq_or_lt with he|he
  · exact (hv hy.1 he.symm).trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_right (min_le_left ..) (w_nn ..)) _)
  have hc := column_pos g l c.blocks.meas v
  refine (hc.trans (positive_scalar (incoming_nn ..) hw.2 (hb hy.1 hξ he)
    c.right.le hd (β_pos a c) (w_nn ..) (w_cap a c v.1))).trans ?_
  exact sub_le_sub_right (le_add_of_nonneg_right (integral_nonneg (fun _ => R_nn ..))) _

#print axioms high_column
end Colouring.Continuum.Residual.Mark
