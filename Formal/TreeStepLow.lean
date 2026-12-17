module

public import TreeStepData
public import TreeGiftTrial
public import StrictReachLength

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


/-! Pins through the longer initial class. These use the ordered lower
test and remain valid before the terminal width is bounded by the gap. -/

structure Pins (f:Rule) (r:I) : Prop where
  state : Lift.State f r
  order : lowerCut (flipOuter f)<lowerCut f
  flat : ∀ᵐ x:I,x<lowerCut (flipOuter f) →
    upperTrace f x=lowerCut f ∧ upperTrace (flipOuter f) x=lowerCut (flipOuter f)
  first : ∀ᵐ p:T,p.1<lowerCut (flipOuter f) →
    (f p=true ↔ p.2.1<lowerCut f ∧ upperTrace f p.2.1<p.2.2)
  last : ∀ᵐ p:T,p.2.2<lowerCut (flipOuter f) →
    (f p=true ↔ p.2.1<lowerCut (flipOuter f) ∧ lowerCut (flipOuter f)<p.1)

theorem low_pins (s:Lift.State f r) (ho:lowerCut (flipOuter f)<lowerCut f)
    {ρ π:ℝ} (hρ:0<ρ) (hπ:0≤π)
    (test:WeightedLayer.LowTest f r π)
    (hc:∀ᵐ x:I,x<lowerCut f → WeightedLayer.rise f x≤1+(r:ℝ)-q f-t f-ρ)
    (hz:∀ᵐ x:I,x<lowerCut (flipOuter f) →
      WeightedLayer.rise f x=0 ∧ WeightedLayer.rise (flipOuter f) x=0) :
    Pins f r := by
  have ha:=s.alt
  have he:WeightedLayer.total (flipOuter f)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    exact hz.mono fun _ h h' => (h h').2
  have hf:∀ᵐ x:I,x<lowerCut (flipOuter f) →
      upperTrace f x=lowerCut f ∧ upperTrace (flipOuter f) x=lowerCut (flipOuter f) :=
    hz.mono fun _ h h' => ⟨Subtype.ext (sub_eq_zero.mp (h h').1),Subtype.ext (sub_eq_zero.mp (h h').2)⟩
  have hh:∀ᵐ p:T,p.1<lowerCut (flipOuter f) → p.2.2<lowerCut f → f p≠true := by
    filter_upwards [WeightedLayer.bottom_required ha s.sign,
      measurePreserving_fst.quasiMeasurePreserving.ae hz,measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae hc)] with p hp hv hu h₁ h₂ hb
    linarith only [hp h₁ h₂ hb,(hv h₁).2,hu h₂,hρ]
  have hpos:0<t f-(r:ℝ):=sub_pos.mpr s.right
  have hd:=WeightedLayer.ordered_reach s.meas ha s.sign s.pos s.left hc
    (by rw [he,zero_div,sub_zero];exact hpos) hπ hρ
    (sub_lt_sub_right (show t f<q f from ho) (r:ℝ)) (by
      rw [he,zero_div,sub_zero]
      exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_right (sub_lt_self _ (show (0:ℝ)<r from s.pos))
        hpos) hπ) test
  have hm:MeasurePreserving (Prod.swap:Pair→Pair) volume volume:=Measure.measurePreserving_swap
  refine ⟨s,ho,hf,?_,?_⟩
  · filter_upwards [hh,measurePreserving_fst.quasiMeasurePreserving.ae hf,
      at_first (hm.quasiMeasurePreserving.ae (WeightedLayer.spectator_lb (flipOuter_alt ha) s.sign.flip)),
      measurePreserving_snd.quasiMeasurePreserving.ae (s.nondegenerate.and (hd.and
        (Terminal.graph_null (upperTrace_mono ha).measurable))),show ∀ᵐ v:T,_ from s.sign,
      measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I)),
      measurePreserving_snd.quasiMeasurePreserving.ae
        ((measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut f))).and
          (measurePreserving_snd.quasiMeasurePreserving.ae
            ((volume.ae_ne (1:I)).and (volume.ae_ne (lowerCut f)))))]
        with p he' h₀ hn ⟨hu,hy,hg⟩ hs hi ⟨h₁,h₂,h₃⟩ hx
    refine ⟨fun h=>?_,fun h=>WeightedLayer.Segment.any_full ha
      (lt_of_le_of_ne p.1.2.1 hi.symm) (hu.mpr h)⟩
    have hl := lt_of_le_of_ne (((threshold_of_bit ha h).trans
      (threshold_le_upperTrace _ _ (lt_of_le_of_ne p.2.2.2.2 h₂))).trans_eq (h₀ hx).1) h₁
    refine ⟨hl,?_⟩
    by_contra ht
    have hl':=lt_of_le_of_ne (le_of_not_gt ht) hg
    have hu':=hy hl (lt_of_le_of_ne (le_of_not_gt (fun hz=>he' hx hz h)) h₃.symm)
      (lt_of_le_of_ne (outDeg f p.2).2.1 (fun e=>hl'.not_ge (le_of_outDeg_zero ha e.symm)))
    have hh':1-(upperTrace (flipOuter f) p.1:ℝ)≤N f p.1 p.2.1:=hn hx
    rw [(h₀ hx).2] at hh'
    have ho':N f p.1 p.2.1+D f p.2.1 p.2.2≤1-(r:ℝ):=hs.mp h
    change 1-t f≤_ at hh'
    linarith only [hu',hh',ho']
  filter_upwards [hh,measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (hf.and (volume.ae_ne (0:I)))),
      at_first (hm.quasiMeasurePreserving.ae s.flip.nondegenerate),
      at_first ((measurePreserving_fst.quasiMeasurePreserving.ae
        ((volume.ae_ne (1:I)).and (volume.ae_ne (lowerCut (flipOuter f))))).and
        (measurePreserving_snd.quasiMeasurePreserving.ae
        ((volume.ae_ne (lowerCut (flipOuter f))).and hf)))]
        with p he' ⟨h₀,hn⟩ hu ⟨⟨h₁,h₂⟩,h₃,hv⟩ hx
  constructor
  · intro h
    have h':flipOuter f (p.2.2,p.2.1,p.1)=true:=h
    exact ⟨lt_of_le_of_ne (((threshold_of_bit (flipOuter_alt ha) h').trans
      (threshold_le_upperTrace _ _ (lt_of_le_of_ne p.1.2.2 h₁))).trans_eq (h₀ hx).2) h₃,
      lt_of_le_of_ne (le_of_not_gt (fun hz=>he' hz (hx.trans ho) h)) h₂.symm⟩
  intro h
  exact WeightedLayer.Segment.any_full (flipOuter_alt ha)
    (lt_of_le_of_ne p.2.2.2.1 hn.symm) (hu.mpr ⟨h.1,(hv h.1).2.trans_lt h.2⟩)

#print axioms low_pins

end Colouring.Continuum.Residual.Arms.Step

