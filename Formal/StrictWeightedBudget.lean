module

public import StrictSupportCash
public import SharpSupportPrelude

@[expose] public section


/-! W07. The joint budget at exact spacing. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

include a b c
theorem full_budget {S:ℝ} (hs:S*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f)) :
    K₀ g l*(i₀ g l*A₀ g l+j₀ g l*B₀ g l)-A₀ g l*B₀ g l≤K₀ g l*W₀ g l S ∧
    i₀ g l*A₀ g l ≤ W₀ g l S ∧ j₀ g l*B₀ g l ≤ W₀ g l S := by
  have ha := Mark.first_width a b c
  have ht : K₀ g l*(i₀ g l*A₀ g l+j₀ g l*B₀ g l)-A₀ g l*B₀ g l≤K₀ g l*W₀ g l S := by
    linarith only [product a b c,mul_le_mul_of_nonneg_left (fund a b c hs ha) (K_pos a c).le]
  refine ⟨ht,A_budget a b c hs ha,?_⟩
  have hb : B₀ g l < i₀ g l*K₀ g l := by
    apply lt_of_mul_lt_mul_left _ (j_pos c).le
    rw [←mul_assoc,mul_comm (j₀ g l) (i₀ g l)]
    exact (B_budget a b c (Mark.small_payment a b c) ha).trans_lt
      ((short a c).trans (mul_lt_mul_of_pos_left (U_lt a c) (mul_pos (i_pos c) (j_pos c))))
  apply le_of_mul_le_mul_left _ (K_pos a c)
  linarith only [ht,mul_nonneg (A_nn a b c) (sub_nonneg.mpr hb.le)]

#print axioms full_budget


end Colouring.Continuum.Residual.Arms
