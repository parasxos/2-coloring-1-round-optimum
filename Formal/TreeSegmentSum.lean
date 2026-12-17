module

public import TreeSegmentHighBits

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

open WeightedLayer (clip total rise rise_int data)
lemma trace_clip (ha:Alternating f) (he:upperCut f=plateauCut f)
    (hf:∀ᵐ x:I,lowerCut f<x → plateauRank f≤upperTrace f x) :
    (∫ x,(upperTrace f x:ℝ)) - ((aCut f)^2+upperExtra f)=
      (q f)^2+clip f (plateauRank f)+plateauCut f*(1-q f) := by
  let G:=fun x=>min (upperTrace f x:ℝ) (plateauCut f)
  have hi := int_unit (upperTrace_mono ha).measurable.subtype_val (fun i => (upperTrace f i).2)
  have hg:Integrable G volume:=hi.inf (integrable_const _)
  have hh:(∫ x,(upperTrace f x:ℝ)) - ((aCut f)^2+upperExtra f)=∫ x,G x := by
    rw [←trace_total ha,←integral_sub hi (traceCharge_int ha)]
    apply integral_congr_ae
    filter_upwards with x
    unfold G traceCharge
    rw [he]
    grind
  have ht:(∫ x in Iio (lowerCut f),G x)=(q f)^2+clip f (plateauRank f) := by
    have hu:(∫ _ in Iio (lowerCut f),q f)=(q f)^2:=by
      rw [setIntegral_const,smul_eq_mul,massIio,sq];rfl
    rw [←hu,clip]
    erw [← integral_add (integrable_const _) (((rise_int ha).inf (integrable_const _)).integrableOn)]
    apply integral_congr_ae
    filter_upwards with x
    change min (upperTrace f x:ℝ) (plateauCut f)=q f+min ((upperTrace f x:ℝ)-q f) (plateauCut f-q f)
    grind
  have hx:(∫ x in Ioi (lowerCut f),G x)=plateauCut f*(1-q f) := by
    have hu:(∫ _ in Ioi (lowerCut f),plateauCut f)=plateauCut f*(1-q f):=by
      rw [setIntegral_const,smul_eq_mul,WeightedLayer.length,mul_comm];rfl
    rw [←hu]
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards [hf] with x hx h'
    exact min_eq_right (hx h')
  rw [hh,WeightedLayer.split_cut hg (lowerCut f),ht,hx]

include d
lemma clip_full :
    clip (flipOuter f) (plateauRank (flipOuter f))=WeightedLayer.total (flipOuter f) := by
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [d.fit.short] with x hx h'
  have ht:=hx ((show x<lowerCut (flipOuter f) from h').trans_le d.fit.right)
  exact min_eq_left (sub_le_sub ht le_rfl)

lemma trace_sum :
    KH f - ((aCut f)^2+upperExtra f) - ((bCut f)^2+upperExtra (flipOuter f)) =
      (q f)^2+clip f (plateauRank f)+plateauCut f*(1-q f)+
      ((t f)^2+WeightedLayer.total (flipOuter f)+plateauCut (flipOuter f)*(1-t f)) := by
  have hh:=trace_clip d.fit.alt d.closed d.floor
  have ht:=trace_clip (flipOuter_alt d.fit.alt) d.closed' d.band_flip
  rw [d.clip_full] at ht
  change _=((q f)^2+clip f (plateauRank f)+plateauCut f*(1-q f))+
    ((q (flipOuter f))^2+WeightedLayer.total (flipOuter f)+plateauCut (flipOuter f)*(1-q (flipOuter f)))
  rw [←hh,←ht,KH,show bCut f=aCut (flipOuter f) from rfl]; ring

lemma g_nonnegative (P:ℝ) :
    0≤(data f r (plateauRank f) (plateauRank (flipOuter f)) P).G := by
  change 0 ≤ (data f r (plateauRank f) (plateauRank (flipOuter f)) (plateauLength f)).G
  rw [d.fit.discrepancy]
  apply setIntegral_nonneg_ae measurableSet_Ioo
  filter_upwards [d.fit.bounds] with x hx h'
  exact sub_nonneg.mpr (hx.1 h'.2)

#print axioms trace_sum
#print axioms g_nonnegative
end Ready

end Colouring.Continuum.Residual.Arms.Swap
