module

public import TreeSegmentStable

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
lemma spectator {x y z i:I} (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hl:∀ᵐ w:I,w<lowerCut f → upperTrace f w≤ i)
    (hx:0<x) (hy:y<lowerCut f) (hz:i<z) : f (x,y,z)=true := by
  obtain ⟨a,_,ha',he⟩:=choose_rank hx (ae_fwd (spectator_lb ha hs))
  obtain ⟨b,hb,hb',hu,hh⟩:=choose_rank hy (he.and hl)
  apply Bool.le_iff_imp.mp (ha ha'.le hb.le le_rfl)
  by_contra hn
  have hw : (outDeg f (a,b):ℝ)≤1-(z:ℝ) :=
    value_upper (flipOuter_alt ha) (i:=b) (x:=a) (z:=z) hn
  exact ((hh hb').trans_lt hz).not_ge (show z≤upperTrace f b from
    by exact le_of_not_gt (fun e => (sub_lt_sub_left (show (upperTrace f b:ℝ)<z from e) 1).not_ge ((hu hb').trans hw)))

lemma left_spectator {x y z:I} (hx:0<x) (hy:y<lowerCut f) (hz:resume f<z) : f (x,y,z)=true :=
  spectator d.alt d.response (Eventually.of_forall fun _ h=>
    (d.low_bound h).trans (d.room.le.trans d.m_ge)) hx hy hz

lemma right_spectator {x y z:I} (hx:0<x) (hy:y<lowerCut (flipOuter f)) (hz:resume f<z) : f (z,y,x)=true :=
  spectator (f:=flipOuter f) (flipOuter_alt d.alt) d.response.flip (d.low'.mono fun _ h h' =>
    (h h').trans d.m_ge) hx hy hz

omit d in
lemma any_full (ha:Alternating f) {x y z:I} (hx:0<x) (hp:(inDeg f (y,z):ℝ)=1) :
    f (x,y,z)=true := by
  by_contra he
  have hh:= value_upper ha he
  linarith only [hh,hp,show (0:ℝ)<x from hx]

lemma clone_guard (i j:I) : Guard f (Terminal.clone f (resume f) i j) := by
  have hy : ∀ᵐ v:I, v≠lowerCut f ∧ v≠lowerCut (flipOuter f) :=
    (volume.ae_ne _).and (volume.ae_ne _)
  have he : ∀ᵐ v:I, 0<v ∧ v<1 := by
    filter_upwards [volume.ae_ne (0:I),volume.ae_ne (1:I)] with v h h'
    exact ⟨lt_of_le_of_ne v.2.1 h.symm,lt_of_le_of_ne v.2.2 h'⟩
  have me : MeasurePreserving (Prod.snd : I×I → I) volume volume := measurePreserving_snd
  have mh : MeasurePreserving (fun p:T=>p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [pair_bits d.meas,measurePreserving_fst.quasiMeasurePreserving.ae he,
    mh.quasiMeasurePreserving.ae hy,measurePreserving_snd.quasiMeasurePreserving.ae
      (me.quasiMeasurePreserving.ae he)] with p hh hx hy hz h
  by_cases hu : resume f < i ∧ resume f<j
  case neg => simpa only [Terminal.clone,ite_eq_right hu] using h.elim hh.1 hh.2
  have hi : 0 < i := (show 0≤lowerCut f from (lowerCut f).2.1).trans_lt (d.qm.trans hu.1)
  have hx' : 0<(if resume f<p.1 then i else p.1) := by split <;> first|exact hi|exact hx.1
  have hz' : 0<(if resume f<p.2.2 then i else p.2.2) := by split <;> first|exact hi|exact hz.1
  rcases h with h|h
  · have hb:=lt_of_le_of_ne ((le_lowerTrace_of_inDeg_one d.alt h).trans (lower_le_cut hz.2)) hy.1
    simp only [Terminal.clone,ite_eq_left hu,ite_eq_right (hb.trans d.qm).not_gt]
    by_cases hv:resume f<p.2.2
    · rw [ite_eq_left hv]; exact d.left_spectator hx' hb hu.1
    rw [ite_eq_right hv];exact any_full d.alt hx' h
  have hb:=lt_of_le_of_ne ((le_lowerTrace_of_inDeg_one (flipOuter_alt d.alt) h).trans (lower_le_cut hx.2)) hy.2
  simp only [Terminal.clone,ite_eq_left hu,ite_eq_right (hb.trans d.tm).not_gt]
  by_cases hv:resume f<p.1
  · rw [ite_eq_left hv]; exact d.right_spectator hz' hb hu.1
  rw [ite_eq_right hv];exact any_full (flipOuter_alt d.alt) hz' h

#print axioms clone_guard
end Segment
end Colouring.Continuum.WeightedLayer
