module

public import StrictCornerAxis
public import StrictCornerJump

@[expose] public section


/-! W09. The normalized left trace has zero excess at the first instant past the initial class. -/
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
theorem stem_forward (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    ∀ x:I,lowerCut (residual g l)<x →
      ∃ y:I,r<y ∧ upperTrace (residual g l) y<x := by
  let d := regime a b c
  have hq := (child_gap a c.blocks).1
  have hl : 0<Strip.L g l := sub_pos.mpr hq
  have hc := (Swap.cuts a b c d).1
  have hu : r<lowerCut (residual g l) := by
    change (r:ℝ)<q (residual g l)
    apply lt_of_mul_lt_mul_left _ hl.le
    rw [hr,hc]
    exact c.right
  obtain ⟨w,hw,hw',hx,he⟩ := choose_rank hu
    ((ι_mem hq).and (ι_ae hq d.phase.left))
  have hs : cRank g l<nA g l (ι g l w) := he ((ι_H hq hc hx).mpr hw')
  refine stem_right (residual_alt hq a.flat.alt) (residual_pins a b c d hr).1
    (no_incoming_price a b c d hr) hw (div_pos (sub_pos.mpr hs) hl) ?_
  filter_upwards [ι_mem₂ hq,ι_ae₂ hq (finite_jump a b c)] with v hv hj hw hd
  erw [div_le_iff₀ hl,mul_comm, residual_after hq a.flat.meas]
  refine le_trans (sub_le_sub_right ?_ _) (hj hv.1 hv.2 ?_)
  · exact nA_order a.flat.meas a.flat.alt _ (ι_antitone hq hw.le)
  change 0<outMiss g l (ι g l v.1) (ι g l v.2)
  erw [←residual_after hq a.flat.meas v]
  exact mul_pos hl hd

#print axioms stem_forward


end Colouring.Continuum.Residual.Arms
