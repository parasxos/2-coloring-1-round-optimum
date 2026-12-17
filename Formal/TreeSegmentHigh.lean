module

public import TreeSegment

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}

namespace Segment
variable (d:Segment f r δ Q)
include d


omit d in
def resume (f:Rule) := plateauRank (flipOuter f)

omit d in
def endLow (f:Rule) : I := ⨆ x:I,⨆ _:x<lowerCut f,upperTrace f x

lemma m_lt : resume f<1 :=
  plateau_ne_one (flipOuter_alt d.alt) (flip_plateau_pos d.nonempty)

lemma m_ge : 1-δ≤(resume f:ℝ) := by
  change _ ≤ plateauCut (flipOuter f)
  have he:=d.gap
  unfold plateauLength at he
  linarith only [he]

lemma qm : lowerCut f<resume f :=
  d.cap.trans_lt (d.room.trans_le d.m_ge)

lemma tm : lowerCut (flipOuter f)<resume f :=
  d.room'.trans_le d.m_ge

lemma edge_len : upperCut (flipOuter f)=plateauCut (flipOuter f) :=
  projection_equal (flipOuter_meas d.meas) (flipOuter_alt d.alt) d.response.flip d.stem'
    (flip_plateau_pos d.nonempty) d.large

lemma low_bound {x:I} (hx:x<lowerCut f) : (upperTrace f x:ℝ)≤ Q := by
  obtain ⟨y,hy,hy',hh⟩:=choose_rank hx d.low
  exact (show (upperTrace f x:ℝ)≤upperTrace f y from upperTrace_mono d.alt hy.le).trans (hh hy')

lemma xq : (endLow f:ℝ) ≤ Q := by
  let a:I:=⟨Q,(lowerCut f).2.1.trans d.cap,(d.room.trans_le (sub_le_self 1
    ((sub_nonneg.mpr (plateauCut_box _).2).trans d.gap))).le⟩
  exact show endLow f≤a from iSup_le fun _=>iSup_le fun h=>d.low_bound h

lemma X_lt : endLow f<resume f := d.xq.trans_lt (d.room.trans_le d.m_ge)

lemma high_incoming {x z:I} (hx:endLow f<x) (hz:z<1) : (inDeg f (x,z):ℝ)≤1-q f := by
  have he : {y | f (y,x,z)=true}⊆Ici (lowerCut f) := by
    intro y hy
    change lowerCut f ≤ y
    refine le_of_not_gt fun h=>hx.not_ge ?_
    have hw : upperTrace f y ≤ endLow f := le_iSup_of_le y (le_iSup_of_le h le_rfl)
    exact (threshold_of_bit d.alt (show f (y,x,z)=true from hy)).trans
      ((threshold_le_upperTrace f y hz).trans hw)
  have hh := measureReal_mono (μ:=volume) he
  rw [measureReal_def volume (Ici _),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut f).2.2)] at hh
  exact hh

lemma upper_out :
    ∀ᵐ y:I,resume f<y → ∀ i:I,i<1 → (outDeg f (i,y):ℝ)≤δ := by
  filter_upwards [d.edge',inverseD_ae (flipOuter_alt d.alt)] with y hy hh hx i hi
  exact ((upper_inverse (flipOuter_meas d.meas) (flipOuter_alt d.alt) y hi).trans_eq
    (congrArg (1-·) hh)).trans (hy hx)

lemma full_bit {x y z:I} (hx:endLow f<x) (hy:y<1) (hz:resume f<z) :
    f (x,y,z)=true := by
  have hh := ae_after (show ∀ᵐ v:T,_ from d.response)
  obtain ⟨u,hu,hu',hv⟩ := choose_rank hx (ae_fwd hh)
  obtain ⟨v,hv',hv'',hw⟩ := choose_rank hy hv
  obtain ⟨w,hw',hw'',he,hd⟩ := choose_rank hz (hw.and d.upper_out)
  apply Bool.le_iff_imp.mp (d.alt hu'.le hv'.le hw''.le)
  apply he.mpr
  change (inDeg f (u,v):ℝ)+outDeg f (v,w)≤_
  linarith only [d.high_incoming hu hv'',hd hw' v hv'',d.short]

lemma full_cell {x z:I} (hx:endLow f<x) (hz:resume f<z) :
    threshold f (x,z)=1 := by
  by_contra hn
  obtain ⟨y,hy,hy'⟩:=exists_between (lt_of_le_of_ne (show threshold f (x,z)≤1 from (threshold f (x,z)).2.2) hn)
  exact hy.not_ge (threshold_of_bit d.alt (d.full_bit hx hy' hz))

lemma plateau_bound : plateauCut f≤(endLow f:ℝ) := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩:=exists_between (show endLow f<plateauRank f from h)
  obtain ⟨z,hz,hz'⟩:=exists_between d.m_lt
  exact (plateau_before_cut d.alt hx' z hz').ne (d.full_cell hx hz)

#print axioms full_cell
end Segment
end Colouring.Continuum.WeightedLayer
