module

public import StrictCornerEdges

@[expose] public section


/-! W09. Exact cap on the right price. -/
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
theorem arm_gap_exact :
    ∀ᵐ x:I,x∈rightSet g l → rightCost g l x≤K₀ g l-
      height g l*(β g l-height g l-Large.gap g)/(β g l-height g l) := by
  filter_upwards [right_pair_cost a b c,right_arm a b c] with x he hh hx
  have hu : M g l x ≤ β g l := sub_nonneg.mp ((mass_row a c hx.1) ▸
    show 0≤∫ y in leftSet g l,centralTrace g l (x,y) from integral_nonneg (fun _ => (ind_box _ _).1))
  have hl := (hh hx).1
  have hm := he hx.1
  have ht := c.right
  have hw : β g l-height g l-Large.gap g≤kLength g l x := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hl)
    exact le_trans (mul_le_mul_of_nonneg_right (sub_le_self _ c.pos.le)
      (by linarith only [ht])) ((mul_comm ..).trans_le hm)
  rw [le_sub_comm,div_le_iff₀ (sub_pos.mpr (hl.trans_le hu)),rightCost,K₀,Euler.rawK,α,height_id]
  linarith only [hm,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hw)]
#print axioms arm_gap_exact


end Colouring.Continuum.Residual.Arms
