module

public import TreeStepWindow

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f:Rule} {r x y : I}

open Mark (nextW)
open Lift (mass_upper)
variable {S T₁ T₂:Set I} {k:ℝ}

abbrev endT (f:Rule):I := lowerCut (flipOuter f)

namespace Pins
variable (d:Pins f r)
include d
theorem below :
    ∀ᵐ p:Pair,p.1<endT f → r<p.2 →
    (p.2<lowerCut f → box f (Ioi r) (1-(r:ℝ)) p=
        (1-t f)*(1-(r:ℝ)-tailWidth f p.2)) ∧
    (lowerCut f<p.2 → box f (Ioi r) (1-(r:ℝ)) p=(1-(r:ℝ))^2) := by
  let s:=d.state
  have ha:=s.alt
  have hu := Measure.measurePreserving_swap.quasiMeasurePreserving.ae
    s.flip.nondegenerate
  filter_upwards [ae_before d.first,ae_after d.first,s.nondegenerate,
    measurePreserving_fst.quasiMeasurePreserving.ae (d.flat.and (ae_rev hu)),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hi ho hn ⟨hl,hh⟩ hz hx hy
  have hm:=hl hx
  constructor
  · intro h
    have hv:Mark.prev f (Ioi r) p=1-t f := by
      refine pin_tail ?_ s.right.le ?_
      · filter_upwards [hh] with z he ht
        exact W_true (WeightedLayer.Segment.any_full (flipOuter_alt ha)
          (lt_of_le_of_ne p.2.2.1 hz.symm) (he.mpr ⟨hx,hm.2.trans_lt ht⟩))
      filter_upwards [hi] with z he ht _
      exact W_false fun hb=>h.not_ge ((hm.1.symm.trans_lt ((he ht).mp hb).2).le)
    have hw:nextW f (Ioi r) p=tailWidth f p.2 := by
      refine pin_tail ?_ (s.left.le.trans (lowerCut_le_upperTrace f (s.pos.trans hy))) ?_
      · filter_upwards [ho] with z he ht
        exact W_true ((he hx).mpr ⟨h,ht⟩)
      filter_upwards [ho] with z he ht _
      exact W_false fun hb=>ht.not_ge ((he hx).mp hb).2.le
    rw [box,hv,hw]
  intro h
  have hv:Mark.prev f (Ioi r) p=1-(r:ℝ) := by
    refine pin_tail ?_ le_rfl ?_
    · filter_upwards with z ht
      exact W_true (WeightedLayer.Segment.any_full ha (s.pos.trans ht)
        (hn.mpr ⟨hx.trans d.order,hm.1.trans_lt h⟩))
    exact Eventually.of_forall fun _ h h'=>(h.not_ge h'.le).elim
  have hw:nextW f (Ioi r) p=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae ho] with z he
    exact W_false fun hb=>h.not_ge ((he hx).mp hb).1.le
  rw [box,hv,hw,sub_zero,sq]

theorem silent : ∀ᵐ p:Pair,endT f<p.1 → p.2<endT f → box f (Ioi r) (1-(r:ℝ)) p=0 := by
  filter_upwards [ae_before d.last] with p hp hx hy
  have hn:Mark.prev f (Ioi r) p=0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae hp] with z he
    exact W_false fun hb=>hx.not_ge ((he hy).mp hb).1.le
  rw [box,hn,zero_mul]

theorem above : ∀ᵐ p:Pair,endT f<p.1 → endT f<p.2 →
    box f (Ioi r) (1-(r:ℝ)) p - box f (Ioi (endT f)) (1-(r:ℝ)) p =
    wedge (Ioo (endT f) (lowerCut f)) (upperTrace f) ((t f-r)*(1-(r:ℝ))) p := by
  have hf:=d.state.meas
  filter_upwards [ae_before d.first,ae_after d.last] with p hi ho hx hy
  have hd:nextW f (Ioi r) p=nextW f (Ioi (endT f)) p := by
    unfold nextW
    rw [WeightedLayer.split_tail (out_int hf p) d.state.right.le]
    rw [add_eq_right]
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [ho] with z he hz
    exact W_false fun hb=>hy.not_ge ((he hz.2).mp hb).1.le
  unfold wedge box
  rw [hd,←sub_mul]
  have hn:Mark.prev f (Ioi r) p - Mark.prev f (Ioi (endT f)) p =
      ∫ z in Ioo r (endT f),W f z p.1 p.2 := by
    unfold Mark.prev
    rw [WeightedLayer.split_tail (in_int hf p) d.state.right.le,add_sub_cancel_right]
  rw [hn]
  by_cases h:p∈shape (Ioo (endT f) (lowerCut f)) (upperTrace f)
  · have hm:(∫ z in Ioo r (endT f),W f z p.1 p.2)=t f-r := by
      have hm: (∫ _ in Ioo r (endT f),(1:ℝ))=t f-r := by
        rw [setIntegral_const,smul_eq_mul,mul_one,massIoo d.state.right.le];rfl
      rw [←hm]
      refine setIntegral_congr_ae measurableSet_Ioo ?_
      filter_upwards [hi] with z he hz
      exact W_true ((he hz.2).mpr ⟨h.1.2,h.2⟩)
    have hh: nextW f (Ioi (endT f)) p=0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (1:I))] with z hz
      exact W_false fun he=>h.2.not_ge ((threshold_of_bit d.state.alt he).trans
        (threshold_le_upperTrace _ _ (lt_of_le_of_ne z.2.2 hz)))
    rw [indicator_of_mem h,hm,hh,sub_zero]
  have hm:(∫ z in Ioo r (endT f),W f z p.1 p.2)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hi] with z he hz
    exact W_false fun hb=>h ⟨⟨hx,((he hz.2).mp hb).1⟩,((he hz.2).mp hb).2⟩
  rw [indicator_of_notMem h,hm,zero_mul]

end Pins
#print axioms Pins.above

end Colouring.Continuum.Residual.Arms.Step

