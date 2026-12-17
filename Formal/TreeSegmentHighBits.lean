module

public import TreeSegmentReady

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

namespace Ready
variable (d:Ready f r)

lemma outer_bits {M:I} (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hc:∀ᵐ p:T,M<p.2.1 → (f p=true ↔ threshold f (p.1,p.2.2)=1)) :
    ∀ᵐ p:T,M<p.2.2 → (f p=true ↔ p.2.1<upperTrace f p.1) := by
  have ht:=show ∀ᵐ v:T,_ from hs
  have hd:=ae_after hc
  filter_upwards [ht,threshold_ae hf ha,
    measurePreserving_snd.quasiMeasurePreserving.ae hd,
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I))),
    at_first (ae_after ht),measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd hd))] with p hv hh h₁ hn h₂ h₃ hm
  constructor
  · intro h
    have hu : p.2.1<threshold f (p.1,p.2.2) := by by_contra ht;simp [ht,h] at hh
    exact hu.trans_le (threshold_le_upperTrace f p.1 (lt_of_le_of_ne p.2.2.2.2 hn))
  intro h
  obtain ⟨z,hz⟩:=lt_iSup_iff.mp h
  obtain ⟨hz,hz'⟩:=lt_iSup_iff.mp hz
  obtain ⟨i,hi,hi',he,hh⟩:=choose_rank (max_lt hz (hm.trans (lt_of_le_of_ne p.2.2.2.2 hn))) (h₂.and h₃)
  have he':=he.mp (bit_of_lt ha (hz'.trans_le (threshold_mono ha
    (show (p.1,z)≤(p.1,i) from ⟨le_rfl,((le_max_left _ _).trans hi.le)⟩))))
  have eq:(outDeg f (p.2.1,i):ℝ)=(outDeg f p.2:ℝ) := by
    apply measureReal_congr
    filter_upwards [hh,h₁] with x hx hy
    exact (hx (lt_of_le_of_lt (le_max_right _ _) hi)).trans (hy hm).symm
  apply hv.mpr
  change (inDeg f (p.1,p.2.1):ℝ)+outDeg f p.2≤_
  rw [←eq];exact he'

include d
lemma bitR : ∀ᵐ p:T,plateauRank (flipOuter f)<p.2.2 → (f p=true ↔ p.2.1<upperTrace f p.1) :=
  outer_bits d.fit.meas d.fit.alt d.fit.response d.bitC
lemma bitL : ∀ᵐ p:T,plateauRank (flipOuter f)<p.1 → (f p=true ↔ p.2.1<upperTrace (flipOuter f) p.2.2) := by
  have h:=outer_bits (M:=plateauRank (flipOuter f)) (flipOuter_meas d.fit.meas)
    (flipOuter_alt d.fit.alt) d.fit.response.flip (reverse_outer.quasiMeasurePreserving.ae d.bitC)
  exact reverse_outer.quasiMeasurePreserving.ae h

theorem regular :
    ∀ᵐ y : I, plateauRank (flipOuter f) < y → HighAt f y ∧ HighAt (flipOuter f) y := by
  have mr : MeasurePreserving (fun p : I × I × I => (p.2.1,p.2.2,p.1)) volume volume :=
    volume_preserving_prodAssoc.comp Measure.measurePreserving_swap
  have mc : MeasurePreserving (fun p : I × I × I => (p.2.1,p.1,p.2.2)) volume volume :=
    volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id volume)).comp (MeasurePreserving.symm MeasurableEquiv.prodAssoc
        volume_preserving_prodAssoc))
  have hr := mr.quasiMeasurePreserving.ae d.bitR
  have hc := mc.quasiMeasurePreserving.ae d.bitC
  have hl := d.bitL
  rw [Measure.volume_eq_prod] at hr hc hl
  have ms : MeasurePreserving (Prod.swap : I×I → I×I) volume volume := Measure.measurePreserving_swap
  filter_upwards [Measure.ae_ae_of_ae_prod hr,Measure.ae_ae_of_ae_prod hc,
    Measure.ae_ae_of_ae_prod hl] with y hy hz hx
  intro hm
  exact ⟨⟨hy.mono fun _ hr => hr hm,hz.mono fun _ hr => hr hm⟩,
    ⟨(ms.quasiMeasurePreserving.ae hx).mono fun _ hr => hr hm,
      (ms.quasiMeasurePreserving.ae hz).mono fun _ hr => hr hm⟩⟩


#print axioms regular
end Ready
end Colouring.Continuum.Residual.Arms.Swap
