module

public import StrictAxesLimit

@[expose] public section


/-! W11. Equality of the two axes by successive limits of ordered comparisons. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip ResetData
open Hessian (N D W)
variable {f : Rule} {r i j x y : I}


lemma axis_le (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hj:Stem f r) (hk:Stem (flipOuter f) r) (hqt:q f+t f<1)
    (hi:HighTest f r) (hn:∀ᵐ p:I×I,threshold f p≠1) :
    endpoint (flipOuter f) r≤endpoint f r := by
  have hq : lowerCut f<1 := (le_add_of_nonneg_right (a:=q f) (b:=t f)
    (lowerCut (flipOuter f)).2.1).trans_lt hqt
  have ht : lowerCut (flipOuter f)<1 :=
    (le_add_of_nonneg_left (a:=t f) (b:=q f) (lowerCut f).2.1).trans_lt hqt
  have mp : MeasurePreserving (Prod.swap:I×I→I×I) volume volume :=
    Measure.measurePreserving_swap
  have h' := null_trace (flipOuter_meas hf) (flipOuter_alt ha) hs.flip hk
    (mp.quasiMeasurePreserving.ae hn)
  have he : ∀ᵐ i:I,lowerCut f< i → lowerCut (flipOuter f)< i →
      endpoint (flipOuter f) r≤envelope f r i := by
    filter_upwards [ae_fwd hi,ae_fwd hn] with i hh hu hi hj
    obtain ⟨w,hw,ht',hw'⟩ := Action.sample_high hh
    have hl : Tendsto (fun n => D f i (w n)) atTop (𝓝 0) :=
      TopAxis.lim_n (flipOuter_meas hf) (flipOuter_alt ha) hw ht' (j:=i) hu
    suffices endpoint (flipOuter f) r≤envelope f r i+0 by simpa using this
    apply ge_of_tendsto (tendsto_const_nhds.add hl)
    filter_upwards [ht'.eventually (lt_mem_nhds hq),ht'.eventually (lt_mem_nhds ht)] with n h₁ h₂
    exact (null_lower hf ha h' (hw n) r).trans ((hw' n hi hj h₁ h₂).trans (axis_upper hf r i (w n)))
  obtain ⟨w,hw,ht',hw'⟩ := Action.sample_high he
  apply ge_of_tendsto (envelope_limit hf ha hj (null_trace hf ha hs hj hn) hw ht')
  filter_upwards [ht'.eventually (lt_mem_nhds hq),ht'.eventually (lt_mem_nhds ht)] with n h₁ h₂
  exact hw' n h₁ h₂

set_option maxHeartbeats 240000 in
theorem axis_identity (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f)
    (hj:Stem f r) (hk:Stem (flipOuter f) r) (_hr:0<r) (_hq:r<lowerCut f)
    (_ht:r<lowerCut (flipOuter f)) (hqt:q f+t f<1) (hi:HighTest f r)
    (ho:HighTest (flipOuter f) r) (hn:volume {p|threshold f p=1}=0) :
    (1+(r:ℝ)-q f-t f)*(q f-t f)=total f-total (flipOuter f) ∧
    (∀ᵐ x:I,lowerCut f<x → upperTrace f x=1) ∧
    (∀ᵐ x:I,lowerCut (flipOuter f)<x → upperTrace (flipOuter f) x=1) := by
  have he : ∀ᵐ p:I×I,threshold f p≠1 := by rw [ae_iff];simpa using hn
  have mp : MeasurePreserving (Prod.swap:I×I→I×I) volume volume :=
    Measure.measurePreserving_swap
  have hu : ∀ᵐ p:I×I,threshold (flipOuter f) p≠1 := mp.quasiMeasurePreserving.ae he
  refine ⟨?_,null_trace hf ha hs hj he,null_trace (flipOuter_meas hf) (flipOuter_alt ha) hs.flip hk hu⟩
  have h₁ := axis_le hf ha hs hj hk hqt hi he
  have h' : q (flipOuter f)+t (flipOuter f)<1 := (add_comm (t f) (q f)).trans_lt hqt
  have h₂ := axis_le (flipOuter_meas hf) (flipOuter_alt ha) hs.flip hk hj h' ho hu
  rw [show flipOuter (flipOuter f)=f from rfl] at h₂
  have hh := le_antisymm h₁ h₂
  unfold endpoint at hh
  unfold t
  linarith only [hh]

#print axioms axis_identity

end Colouring.Continuum.WeightedLayer
