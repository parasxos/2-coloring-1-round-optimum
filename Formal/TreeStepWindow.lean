module

public import TreeStepBound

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

open Mark (nextW)
open Lift (mass_upper)
variable {S T₁ T₂:Set I} {k:ℝ}


def window (f:Rule) (S:Set I) (k:ℝ) := (S ×ˢ S).indicator (box f S k)
def tile (A B:Set I) (k:ℝ) := (A ×ˢ B).indicator (fun _=>k)
def line (A B:Set I) (H:I→ℝ) := (A ×ˢ B).indicator (fun p=>H p.1)
def shape (A:Set I) (F:I→I) := {p:Pair|p.1∈A ∧ F p.1<p.2}
def wedge (A:Set I) (F:I→I) (k:ℝ) := (shape A F).indicator (fun _=>k)

lemma window_bd (hf:Measurable f) (hs:MeasurableSet S) (k:ℝ) :
    Bounded (window f S k) := (box_bd hf hs k).indicator (hs.prod hs)
lemma window_int (f:Rule) (hs:MeasurableSet S) (k:ℝ) :
    (∫ p,window f S k p)=priceAt f S k := integral_indicator (hs.prod hs)
lemma tile_bd (ha:MeasurableSet T₁) (hb:MeasurableSet T₂) (k:ℝ) :
    Bounded (tile T₁ T₂ k) := (Bounded.const k).indicator (ha.prod hb)
lemma tile_int (ha:MeasurableSet T₁) (hb:MeasurableSet T₂) (k:ℝ) :
    (∫ p,tile T₁ T₂ k p)=volume.real T₁*volume.real T₂*k := by
  rw [tile,integral_indicator (ha.prod hb),setIntegral_const,smul_eq_mul,Tree.vprod]
lemma line_bd (ha:MeasurableSet T₁) (hb:MeasurableSet T₂) {H:I→ℝ} (hh:Bounded H) :
    Bounded (line T₁ T₂ H) := (hh.comp measurable_fst).indicator (ha.prod hb)
lemma line_int (ha:MeasurableSet T₁) (hb:MeasurableSet T₂) {H:I→ℝ} (hh:Bounded H) :
    (∫ p,line T₁ T₂ H p)=(∫ x in T₁,H x)*volume.real T₂ := by
  erw [line,integral_indicator (ha.prod hb),Measure.volume_eq_prod (α:=I) (β:=I),
    setIntegral_prod _ (hh.comp measurable_fst).int.integrableOn]
  simp only [setIntegral_const,smul_eq_mul,integral_const_mul]
  ring
lemma line_swap (ha:MeasurableSet T₁) (hb:MeasurableSet T₂) {H:I→ℝ} (hh:Bounded H) :
    (∫ p:Pair,line T₁ T₂ H p.swap)=(∫ x in T₁,H x)*volume.real T₂ := by
  rw [←line_int ha hb hh]
  have h : MeasurePreserving (MeasurableEquiv.prodComm : Pair ≃ᵐ Pair) volume volume:=Measure.measurePreserving_swap
  exact h.integral_comp' _
lemma shape_meas (ha:MeasurableSet T₁) {F:I→I} (hf:Measurable F) :
    MeasurableSet (shape T₁ F) :=
  (ha.preimage measurable_fst).inter (measurableSet_lt ((hf.comp measurable_fst).subtype_val) (measurable_snd.subtype_val))
lemma wedge_bd (ha:MeasurableSet T₁) {F:I→I} (hf:Measurable F) (k:ℝ) :
    Bounded (wedge T₁ F k) := (Bounded.const k).indicator (shape_meas ha hf)
lemma wedge_int (ha:MeasurableSet T₁) {F:I→I} (hf:Measurable F) (k:ℝ) :
    (∫ p,wedge T₁ F k p)=(∫ x in T₁,1-(F x:ℝ))*k := by
  erw [Measure.volume_eq_prod (α:=I) (β:=I),integral_prod _ (wedge_bd ha hf k).int,
    ←integral_mul_const,←integral_indicator ha]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx:x∈T₁
  · rw [indicator_of_mem hx,←mass_upper (F x),←smul_eq_mul,←setIntegral_const,
      ←integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with y
    simp [wedge,shape,hx,indicator]
  rw [indicator_of_notMem hx]
  exact integral_eq_zero_of_ae (Eventually.of_forall fun _=>indicator_of_notMem
    (show (_,_)∉shape T₁ F from fun h=>hx h.1) _)

lemma in_int (hf:Measurable f) (p:Pair) :
    Integrable (fun z=>W f z p.1 p.2) volume :=
  ((bbits hf).comp (measurable_id.prodMk measurable_const)).int
lemma out_int (hf:Measurable f) (p:Pair) :
    Integrable (fun z=>W f p.1 p.2 z) volume :=
  ((bbits hf).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).int

lemma pin_tail {F:I→ℝ} (h:∀ᵐ z:I,x<z → F z=1) (hl:y≤x)
    (h':∀ᵐ z:I,z<x → y<z → F z=0) :
    (∫ z in Ioi y,F z)=1-(x:ℝ) := by
  rw [←integral_indicator measurableSet_Ioi,←mass_upper,←integral_indicator_one measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards [h,h',volume.ae_ne x] with z hz ht hn
  rcases lt_or_gt_of_ne hn with he|he
  · rw [indicator_of_notMem (show z∉Ioi x from he.not_gt)]
    by_cases hw:y<z
    · exact (indicator_of_mem (show z∈Ioi y from hw) F).trans (ht he hw)
    exact indicator_of_notMem (show z∉Ioi y from hw) _
  rw [indicator_of_mem (show z∈Ioi y from hl.trans_lt he),
    indicator_of_mem (show z∈Ioi x from he),hz he];rfl

#print axioms wedge_int

end Colouring.Continuum.Residual.Arms.Step

