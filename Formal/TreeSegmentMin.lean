module

public import TreeSegmentGuard
public import TreeSegmentPlay
public import TreeSegmentLimits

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

open Terminal
variable (h : Stable f r)
include h
omit d h in
private lemma neg_value (r:I) (k:Rule) (hk:Measurable k) :
    -value k r = ∫ q, (bit (pair k q).1-(1-(r:ℝ)))*bit (pair k q).2 := by
  let A:=Tree.both (event k)
  let B : Set Tree.Quad := Prod.snd ⁻¹' (event k)
  have ha : MeasurableSet A := ((event_meas hk).preimage (show Measurable Tree.left from by
    unfold Tree.left;fun_prop)).inter ((event_meas hk).preimage measurable_snd)
  have hb : MeasurableSet B := (event_meas hk).preimage measurable_snd
  have hm : volume.real B=Tree.M (event k) :=
    (show MeasurePreserving (Prod.snd : Tree.Quad→T) volume volume from
      measurePreserving_snd).measureReal_preimage (event_meas hk).nullMeasurableSet
  change -((1-(r:ℝ))*Tree.M (event k)-volume.real A)=_
  erw [neg_sub,←hm,←integral_indicator_one ha,←integral_indicator_one hb,←integral_const_mul,
    ←integral_sub ((integrable_const 1).indicator ha) (((integrable_const 1).indicator hb).const_mul _)]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hx:k (v.1,v.2.1,v.2.2.1)=true <;> by_cases hy:k v.2=true <;>
    simp [pair,A,B,Tree.both,event,Tree.left,indicator,bit,hx,hy]

lemma clone_value : ∀ᵐ i, ∀ᵐ j, point (clone f (resume f) i j)=point f := by
  have he := average d (G:=fun k=> -value k r)
    (fun p=> (bit p.1-(1-(r:ℝ)))*bit p.2)
    (by intro x; unfold bit; split <;> split <;> rw [Real.norm_eq_abs,abs_le] <;> constructor <;>
          linarith only [r.2.1,r.2.2]) (neg_value r)
    (Eventually.of_forall fun z=>neg_le_neg (h.best _ (clone_meas d.meas _ _ _)
      (d.clone_guard z.1 z.2)))
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with i hi
  filter_upwards [hi] with j hj
  let k := clone f (resume f) i j
  have hk:Measurable k:= clone_meas d.meas _ _ _
  have hx:value k r=value f r:=neg_injective hj
  have hm:mean k=mean f := h.tie _ hk (d.clone_guard i j) hx
  have hu : Tree.J (event k) = Tree.J (event f) := by
    change (1-(r:ℝ))*mean k-Tree.J (event k)=(1-(r:ℝ))*mean f-Tree.J (event f) at hx
    rw [hm] at hx
    exact sub_right_inj.mp hx
  exact Prod.ext (by change agreement volume k=agreement volume f;rw [agreement_event hk,
    agreement_event d.meas,hm,hu]) hm

omit d h in
private lemma guard_lim {k:Rule} {v:ℕ → Rule} (hv:Converges v k)
    (he:∀ n,Guard f (v n)) : Guard f k := by
  filter_upwards [hv,ae_all_iff.mpr he] with x hx hh h
  obtain ⟨n,hn⟩:=hx.exists
  exact hn.symm.trans (hh n h)

lemma half_score :
    ∀ᵐ i, resume f < i → point (half f (resume f) i) = point f ∧ Guard f (half f (resume f) i) := by
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have hg := mp.quasiMeasurePreserving.ae
    (graph_null (upperTrace_mono (flipOuter_alt d.alt)).measurable)
  rw [Measure.volume_eq_prod] at hg
  filter_upwards [d.clone_value h,Measure.ae_ae_of_ae_prod hg] with i hp hi
  intro hh
  obtain ⟨z,hz,ht,h₀⟩ := Action.sample_high hp
  have hu:=d.half_limit hh hi hz ht
  exact ⟨point_lim (fun _ => clone_meas d.meas _ _ _)
    (half_meas d.meas d.alt _ _) hu (Eventually.of_forall h₀),
    guard_lim hu (fun _=>d.clone_guard _ _)⟩

theorem terminal_score :
    value (terminalRule f (resume f)) r=value f r ∧ Guard f (terminalRule f (resume f)) := by
  obtain ⟨z,hz,ht,h₀⟩ := Action.sample_high (d.half_score h)
  have hu:=d.second_limit h hz ht
  let k:=terminalRule f (resume f)
  have hk:Measurable k:=terminal_meas d.meas d.alt _
  have hh : point k=point f := point_lim (fun _ => half_meas d.meas d.alt _ _)
    hk hu ((ht.eventually (lt_mem_nhds d.m_lt)).mono fun n hn=>(h₀ n hn).1)
  have he : agreement volume k=agreement volume f:=congrArg Prod.fst hh
  have hm : mean k=mean f:=congrArg Prod.snd hh
  rw [agreement_event hk,agreement_event d.meas,hm] at he
  constructor
  · change (1-(r:ℝ))*mean k-Tree.J (event k)=(1-(r:ℝ))*mean f-Tree.J (event f)
    rw [hm];linarith only [he]
  filter_upwards [hu,ae_all_iff.mpr fun n=>
    (show ∀ᵐ v:T,resume f < z n → ((inDeg f v.2:ℝ)=1 ∨ (outDeg f (v.1,v.2.1):ℝ)=1) →
      half f (resume f) (z n) v=true from by
        by_cases he : resume f<z n
        · exact ((h₀ n he).2).mono fun v hv _=>hv
        exact Eventually.of_forall fun _ h=>False.elim (he h))] with v hv hh h
  obtain ⟨n,hn,hu⟩ := (hv.and (ht.eventually (lt_mem_nhds d.m_lt))).exists
  exact hn.symm.trans (hh n hu h)

#print axioms terminal_score
end Segment
end Colouring.Continuum.WeightedLayer
