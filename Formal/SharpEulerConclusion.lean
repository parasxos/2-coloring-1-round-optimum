module

public import SharpEulerJoin
public import StrictEulerBudget
public import TreeEulerUpper

@[expose] public section


/-! R10 through R12. Quantitative restrictions on the actual first
residual, obtained before claiming any structure on its two traces. -/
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
theorem narrow : 0.068*u g < height g l ∧ Large.gap g < 0.096*u g := by
  by_contra! h
  have hr : height g l ≤ 0.068*u g ∨ 0.096*u g ≤ Large.gap g :=
    or_iff_not_imp_left.mpr fun hw => h (lt_of_not_ge hw)
  obtain ⟨ha,hd,S,_,hs,he⟩ := price_gap a b c hr
  have hp := Arms.budget a b c hs ha (R_bd a.flat.meas l)
    ((R_anti a.flat.meas a.flat.alt l).antitoneOn _)
    (Eventually.of_forall fun _ h => R_box a c h.1)
  exact (he hp.2.2).not_ge (euler_upper a b c ha hd)

#print axioms narrow
end Colouring.Continuum.Residual.Mark
