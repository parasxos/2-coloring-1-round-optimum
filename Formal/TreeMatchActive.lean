module

public import TreeMatchFinal
public import TreeMatchTrial
public import TreeMatchPair

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

/-! K08. Weighted active pair at a fresh prefix of the optimizing child. -/

include a b c
theorem active_pair (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    {u:Rule} {w:I} {p':Blocks} (d:Step.Fresh (residual g l) u r w p') :
    Step.active (residual g l) r (w:ℝ) (z g/dil g l) := by
  refine d.active_test (source a b c hp hr) ?_ ?_
  · exact pos_of_mul_pos_right (((rise_lengths a b c hp hr).1).trans_gt
      (positive_area a b c)) (sq_nonneg _)
  have he : z g/dil g l*(r:ℝ) = Large.gap g*cRank g l/Strip.L g l^2 := by
    have hu:=upos a.term.sel
    have hh:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
    unfold z dil
    rw [←hr]
    field_simp
  rw [he]
  exact Lifting.patched_trial a b c hr d.meas d.guard d.value

#print axioms active_pair
end Colouring.Continuum.Residual.Arms.Swap
