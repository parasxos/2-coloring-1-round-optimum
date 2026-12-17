module

public import TreeSegmentCharge

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}

namespace Segment

open Terminal
variable (d:Segment f r δ Q) (h:Stable f r)
  (hl:Pinned f r) (hr:Pinned (flipOuter f) r) (hQ:Q<1+(r:ℝ)-t f)

lemma pinned_trace (ha:Alternating f) (hp:Pinned f r) :
    ∀ᵐ z,z<r → upperTrace f z=lowerCut f := by
  filter_upwards [(show ∀ᵐ x:I, ∀ᵐ a:I,∀ᵐ b:I,x<r → f (x,a,b)=true → (inDeg f (a,b):ℝ)=1 from by
    unfold Pinned at hp
    rw [Measure.volume_eq_prod] at hp
    exact (Measure.ae_ae_of_ae_prod hp).mono fun _ e=>ae_fwd e),volume.ae_ne (0:I)] with z hz hn h
  refine le_antisymm ?_ (lowerCut_le_upperTrace f (lt_of_le_of_ne z.2.1 hn.symm))
  by_contra! h'
  obtain ⟨y,hy⟩:=lt_iSup_iff.mp h'
  obtain ⟨hy,hy'⟩:=lt_iSup_iff.mp hy
  obtain ⟨i,hi,hi',hv⟩:=choose_rank hy' hz
  obtain ⟨j,hj,hj',hu⟩:=choose_rank hy hv
  have he:=hu h (bit_of_lt ha (hi'.trans_le
    (threshold_mono ha (show (z,y)≤(z,j) from ⟨le_rfl,hj.le⟩))))
  exact hi.not_ge ((le_lowerTrace_of_inDeg_one ha he).trans (lower_le_cut hj'))

include d h hl hr hQ
lemma inverse_over {y:I} (hy:resume f<y) : (resume f:ℝ) ≤ inverseTrace (flipOuter f) y := by
  rw [←massIio (resume f)]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [d.traced h hl hr hQ] with x hx he
  exact (hx he).trans hy.le

lemma rectangle : ∀ᵐ p:I×I,threshold f p=1 ↔ plateauRank f<p.1 ∧ resume f<p.2 := by
  have mh : MeasurePreserving (Prod.fst : I×I→I) volume volume := measurePreserving_fst
  have mt : MeasurePreserving (Prod.snd : I×I→I) volume volume := measurePreserving_snd
  filter_upwards [top_sign d.meas d.alt d.response,mh.quasiMeasurePreserving.ae
    (inv_limits d.meas d.alt d.response),mh.quasiMeasurePreserving.ae
    ((volume.ae_ne (plateauRank f)).and (volume.ae_ne (1:I))),mt.quasiMeasurePreserving.ae
    ((volume.ae_ne (resume f)).and (volume.ae_ne (1:I)))] with p hs he hx hy
  constructor
  · intro h'
    have h₁ : p.1<1 :=lt_of_le_of_ne p.1.2.2 hx.2
    have h₂ : p.2<1 :=lt_of_le_of_ne p.2.2.2 hy.2
    exact ⟨lt_of_le_of_ne (le_of_not_gt fun H=>(plateau_before_cut d.alt (x:=p.1) H p.2 h₂).ne h') hx.1.symm,
      lt_of_le_of_ne (le_of_not_gt fun H=>(plateau_before_cut (flipOuter_alt d.alt)
        (x:=p.2) H p.1 h₁).ne h') hy.1.symm⟩
  rintro ⟨hu,hv⟩
  apply hs.mpr
  have ee:=he.2 hu
  unfold topLength at ee
  rw [d.edge_len] at ee
  linarith only [ee,d.inverse_over h hl hr hQ hv,show plateauCut (flipOuter f)=(resume f:ℝ) from rfl]

theorem terminal :
    TerminalData f r (plateauRank f) (resume f) (plateauLength f) := by
  have hh:=d.traced h hl hr hQ
  refine ⟨d.meas,d.alt,d.response,d.cut.trans (upper_le_plateau f),d.tm.le,d.m_lt,
    (show 1-(resume f:ℝ)≤δ from by linarith only [d.m_ge]).trans_lt d.short,
    sub_nonneg.mpr (plateauCut_box f).2,?_,pinned_trace d.alt hl,
    pinned_trace (flipOuter_alt d.alt) hr,?_,hh,?_,d.rectangle h hl hr hQ⟩
  · filter_upwards [trace_floor d.meas d.alt d.response d.stem] with z hz hv
    exact sub_le_sub_left (hz hv.1) 1
  · filter_upwards [hh,trace_floor (flipOuter_meas d.meas) (flipOuter_alt d.alt) d.response.flip d.stem']
      with z hz hi hv
    exact le_antisymm (hz hv.2) (hi hv.1)
  exact Eventually.of_forall fun _ h'=>upper_after_cut (flipOuter_alt d.alt) (d.edge_len.trans_lt h')

#print axioms terminal
end Segment
end Colouring.Continuum.WeightedLayer
