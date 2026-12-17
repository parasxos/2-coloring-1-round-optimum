module

public import TreeSegmentActive
public import SharpChildClamp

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
  (hl:Pinned f r) (hr:Pinned (flipOuter f) r)
include d h
theorem trace_left : ∀ᵐ z,upperTrace (reset f) z=upperTrace f z := by
  filter_upwards [d.before h,volume.ae_ne (plateauRank f)] with z hz hn
  rw [reset,trace_term d.alt d.m_lt ((upper_le_plateau f).trans
    (d.plateau_bound.trans (show (endLow f:ℝ)≤resume f from d.X_lt.le)))]
  unfold clampAt
  rcases hn.lt_or_gt with he|he
  · have hb:=hz he
    rw [ite_eq_right (hb.trans_lt d.m_lt).ne,min_eq_left hb]
  rw [upper_after_cut d.alt ((upper_le_plateau f).trans_lt he),ite_eq_left rfl]

omit h in
theorem trace_right (z:I) : upperTrace (flipOuter (reset f)) z =
    clampAt (resume f) (upperTrace (flipOuter f) z) := by
  rw [reset,←terminal_symm]
  exact trace_term (flipOuter_alt d.alt) d.m_lt d.edge_len.le _

include hl hr
lemma reset_response : OneAtTies (1-(r:ℝ)) (reset f) := by
  obtain ⟨he,hg⟩:=d.terminal_score h
  have hs:=h.strict _ d.reset_meas hg he
  have h₁:=active_side d.meas d.alt d.response d.pos d.left hl d.fix
  have h₂:=active_side (flipOuter_meas d.meas) (flipOuter_alt d.alt)
    d.response.flip d.pos d.right hr d.fix'
  filter_upwards [hs,h₁,reverse_outer.quasiMeasurePreserving.ae h₂,hg] with v hv hx hy hz
  by_cases hu : (inDeg f v.2:ℝ)=1
  · exact iff_of_true (hz (Or.inl hu)) (hx hu)
  by_cases hw : (outDeg f (v.1,v.2.1):ℝ)=1
  · refine iff_of_true (hz (Or.inr hw)) ?_
    unfold incident
    rw [add_comm]
    exact hy hw
  obtain ⟨h₁,h₂⟩:=hv hu hw
  exact h₁.trans ⟨fun h=>h.le,fun h=>lt_of_le_of_ne h h₂⟩

lemma reset_excess : excess (reset f) r=excess f r := by
  obtain ⟨he,hg⟩:=d.terminal_score h
  obtain ⟨hp,hm⟩:=pinned_reset d.pos d.left hl d.fix hg
  obtain ⟨hp',hm'⟩:=pinned_reset d.pos d.right hr d.fix' (guard_flip hg)
  have hh:=h.station _ d.reset_meas d.reset_alt hg he
  rw [top_charge d.reset_meas d.reset_alt (d.reset_response h hl hr) hp hp',
    top_charge d.meas d.alt d.response hl hr,h.tie _ d.reset_meas hg he,hm,hm'] at hh
  exact add_left_cancel hh

theorem traced (hQ:Q<1+(r:ℝ)-t f) :
    ∀ᵐ z,z<resume f → upperTrace (flipOuter f) z ≤ resume f :=
  d.trace_cap hQ d.reset_alt (d.trace_left h) (Eventually.of_forall d.trace_right)
    (d.reset_excess h hl hr)

#print axioms traced
end Segment
end Colouring.Continuum.WeightedLayer
