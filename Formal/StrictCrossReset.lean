module

public import StrictCrossWide
public import TreeStripCube

@[expose] public section


/-! R07. The reset stays optimal also when the final block would reach or pass t. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable {β:I} (ha : area f=0) (d : Wide g h l β)
include a d
lemma gap : lowerCut g < σ β := by
  change q g < 1-(β:ℝ)
  linarith only [show q g < 0.476 from a.q_eq.trans_lt a.trim.2.1,show (β:ℝ)<q g from d.low]

include c ha
lemma price : ∀ᵐ r : Pair, r.1 ∈ Ioo (lowerCut g) (σ l) → r.2 ∈ Ioo (σ β) (σ l) →
    N h r.1 r.2 = 1-q g := by
  filter_upwards [income a c ha,ae_before d.cube,ae_before (c.upper_pin a)] with r hi hh hu hx hy
  refine le_antisymm (hi hx.1) ?_
  rw [q,← length]
  refine len_ae (show Ioi (lowerCut g) ≤ᵐ[volume] inc h r.1 r.2 from ?_)
  filter_upwards [hh,hu,volume.ae_ne (σ l)] with z hz hz' he ht
  rcases lt_or_gt_of_ne he with h|h
  · exact hz ⟨ht,h⟩ hx hy
  exact hz' h hx.1 hx.2 ((gap a d).trans hy.1)

theorem reset :
    Measurable (Layer.extendRule g h l β) ∧ Optimal 0 (Layer.extendRule g h l β) := by
  suffices hh : ResetData h (Ioo (σ β) (σ l)) (Ioo (lowerCut g) (σ β)) (Ioo (lowerCut g) (σ l))
      (σ l) (lowerCut (flipOuter g)) from hh.apply
  have hw := unitInterval.symm_lt_symm.mpr d.wider
  refine ⟨c.meas,c.opt,measurableSet_Ioo,measurableSet_Ioo,disjoint_left.mpr
    (fun _ hx hy => hx.1.not_gt hy.2),?_,?_,?_,?_,d.approach⟩
  · filter_upwards [d.cube] with v hv hi hj hk
    exact iff_of_true (hv ⟨(gap a d).trans hi.1,hi.2⟩ ⟨hj.1,hj.2.trans hw⟩ hk)
      (((Layer.order a).trans (gap a d)).trans hk.1)
  · filter_upwards [ae_before ((c.upper_pin a).and (low_stop a c ha)),ae_after (c.low_out a)]
      with r hr hs hi hj
    constructor
    · filter_upwards [hr,volume.ae_ne (lowerCut g),volume.ae_ne (σ l)] with x hx hq hl
      refine ⟨fun h' => hx.1 h' ((gap a d).trans hi.1) hi.2 hj.1,fun hb => ?_⟩
      rcases lt_or_gt_of_ne hl with h'|h'
      · exact .inr ⟨lt_of_le_of_ne (le_of_not_gt (fun hm => hx.2 hm ((gap a d).trans hi.1) hb))
          hq.symm,h'⟩
      exact .inl h'
    filter_upwards [hs,volume.ae_ne (lowerCut (flipOuter g))] with z hz hn hb
    exact lt_of_le_of_ne (le_of_not_gt (fun h' => hz ((Layer.less_cut a).trans hj.1) h' hb)) hn.symm
  · refine ⟨fun _ => 1-q g,?_⟩
    filter_upwards [ae_rev (price a c ha d)] with i hi hx
    filter_upwards [hi] with x hx' hm
    exact hx' hm hx
  filter_upwards [ae_fwd (c.out_flat a)] with j hj _
  filter_upwards [hj] with z hz hx
  exact (hz hx).trans (sub_le_sub_left (show (l:ℝ) ≤ firstLow f from c.flat) _)

#print axioms reset


end Colouring.Continuum.CrossStrip
