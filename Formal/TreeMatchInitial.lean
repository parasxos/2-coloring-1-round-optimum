module

public import TreeMatchLowCost

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Insert
open ZPlateau Strip
open Hessian (W N W_true W_false)
open Collapse (Bounded bbits)
variable {f:Rule} {μ:Measure I} [IsFiniteMeasure μ] {x y z:I} {A K L D m d:ℝ} {X:Set I} {H:Set Pair}

open Localize.Match (base lower increment)

open Step (cut endT rev shape)
variable {r:I}


abbrev law (f:Rule) := volume.restrict (cut f)
abbrev gapRanks (f:Rule):=Ioo (endT f) (lowerCut f)
abbrev initialGate (f:Rule):=Step.shape (gapRanks f) (upperTrace f)

lemma from_volume (f:Rule) (K:ℝ) :
    price (law f) (rev f) K=Step.priceAt (rev f) (cut f) K := by
  rw [price,law,Measure.prod_restrict,←Measure.volume_eq_prod];rfl

variable (p:Step.Pins f r)
include p

lemma gate_sub : initialGate f ⊆ gapRanks f ×ˢ (gapRanks f)ᶜ := by
  intro v hv
  have he:0<v.1:=p.state.pos.trans (p.state.right.trans hv.1.1)
  exact ⟨hv.1,fun h=>h.2.not_ge ((lowerCut_le_upperTrace f he).trans hv.2.le)⟩

lemma high_start : Core (law f) (rev f) (gapRanks f) (initialGate f)
    (1-t f) (q f-t f) (WeightedLayer.total f) := by
  have hh:MeasurableSet (gapRanks f):=measurableSet_Ioo
  have hm:MeasurableSet (initialGate f):=Step.shape_meas hh (upperTrace_mono p.state.alt).measurable
  have hs:MeasurableSet (cut f):=measurableSet_Ioi
  have hl:(law f).real univ=1-t f:=by
    rw [law,OneFlat.restrict_mass MeasurableSet.univ,univ_inter]
    exact Lift.mass_upper _
  refine ⟨Step.rev_meas p.state.meas,hh,hm,gate_sub p,hl,?_,?_,?_,?_⟩
  · rw [law,OneFlat.restrict_mass hh,inter_eq_self_of_subset_left
      (show gapRanks f⊆cut f from fun _ h=>h.1),massIoo p.order.le];rfl
  · have he:initialGate f⊆cut f ×ˢ cut f := by
      intro v hv
      have h:0<v.1:=p.state.pos.trans (p.state.right.trans hv.1.1)
      exact ⟨hv.1.1,p.order.trans ((lowerCut_le_upperTrace f h).trans_lt hv.2)⟩
    rw [law,Measure.prod_restrict,←Measure.volume_eq_prod,OneFlat.restrict_mass hm,
      inter_eq_self_of_subset_left he]
    have hu:=Step.wedge_int hh (upperTrace_mono p.state.alt).measurable 1
    have hu':volume.real (initialGate f)=(∫ x in gapRanks f,1-(upperTrace f x:ℝ))*1:=
      (integral_indicator_one hm).symm.trans hu
    rw [hu',p.tail_eq]
    ring
  · rw [law,Measure.prod_restrict,←Measure.volume_eq_prod]
    filter_upwards [ae_restrict_of_ae p.state.nondegenerate] with v hv h
    constructor
    · apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_of_ae (volume.ae_ne (0:I))] with i hi
      have he:=WeightedLayer.Segment.any_full p.state.alt (lt_of_le_of_ne i.2.1 hi.symm)
        (hv.mpr ⟨h.1.2,h.2⟩)
      exact W_false (by simp [rev,he])
    rw [←hl,←mul_one ((law f).real _),←smul_eq_mul,←integral_const]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (volume.ae_ne (1:I))] with i hi
    have he:f (v.1,v.2,i)≠true:=fun hb=>h.2.not_ge ((threshold_of_bit p.state.alt hb).trans
      (threshold_le_upperTrace _ _ (lt_of_le_of_ne i.2.2 hi)))
    exact W_true (by simpa [rev] using he)
  exact ⟨endT f,p.state.pos.trans p.state.right,ae_restrict_mem hs⟩

#print axioms high_start

end Colouring.Continuum.Residual.Arms.Insert

