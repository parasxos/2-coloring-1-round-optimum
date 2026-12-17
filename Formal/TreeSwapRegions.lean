module

public import TreeSwapSides

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {A B:Tables} {T:Plan}

open ResetData
lemma mi_bd (g:Rule) (l:I) (hh:Measurable h) : Bounded (missingIn g h l) :=
  Large.slot_bd ((Bounded.const 1).sub ((Collapse.bbits hh).comp measurable_swap)) _ _
lemma mo_bd (g:Rule) (l:I) (hh:Measurable h) : Bounded (missingOut g h l) :=
  Large.slot_bd ((Bounded.const 1).sub ((Collapse.bbits hh).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))) _ _

include a b c d
theorem inner_degrees :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      N h v.1 v.2=1-q g-missingIn g h l v ∧
      D h v.1 v.2=1-q g-missingOut g h l v+Mark.outX g h v := by
  have hq := (child_gap a c.blocks).1.le
  filter_upwards [pair_data a b c,edges_cash a b c d.phase.toBorder] with v hv he hx hy
  have mi : volume.real (inc h v.1 v.2 ∩ J g l)=Strip.L g l-missingIn g h l v :=
    mass_identity (V:=fun z => W h z v.1 v.2) ((Collapse.bbits c.blocks.meas).comp
      (measurable_id.prodMk measurable_const)).int (inc_meas c.blocks.meas ..) hq
      (Eventually.of_forall fun _ _ => rfl)
  have mo : volume.real (outSet h v.1 v.2 ∩ J g l)=Strip.L g l-missingOut g h l v :=
    mass_identity (V:=fun z => W h v.1 v.2 z) ((Collapse.bbits c.blocks.meas).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).int (out_meas c.blocks.meas ..) hq
      (Eventually.of_forall fun _ _ => rfl)
  have hu : Mark.outX g h v=volume.real (Strip.band g∩outSet h v.1 v.2) := by
    change (∫ x in Strip.band g,(outSet h v.1 v.2).indicator (1:I→ℝ) x)=_
    rw [integral_indicator_one (out_meas c.blocks.meas ..),measureReal_def,measureReal_def,
      Measure.restrict_apply (out_meas c.blocks.meas ..),inter_comm]
  have hw := common_mass hq (out_meas c.blocks.meas _ _) (he hx hy).2.2.2 (hv hx hy).out_small
  constructor
  · linarith only [mi,(hv hx hy).inc_mass,(hv hx hy).inc_eq]
  rw [← hu,mo,Strip.L,unitInterval.coe_symm_eq] at hw
  change D h v.1 v.2 - Mark.outX g h v=_ at hw
  linarith only [hw]

theorem band_degrees :
    ∀ᵐ v:Pair,v.2∈Strip.band g →
      (v.1∈J g l → D h v.1 v.2=1-q g+Large.gap g*bandBit g l v.1) ∧
      (v.1∈Strip.band g → D h v.1 v.2=1-q g) := by
  filter_upwards [(Mark.pins a b c).through,ae_after (B a b c d),
    ae_after (cube_zero_of a b c d.phase.toBorder)] with v hv hh hz hy
  constructor
  · intro hx
    rw [hv (a.term.sel.orient.trans_lt hx.1) hy]
    congr 1
    rw [Large.gap,← band_mass a.term.sel,← smul_eq_mul,← setIntegral_const]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hh] with z h' he
    by_cases hw:v.1∈leftSet g l
    · rw [bandBit,indicator_of_mem hw,Pi.one_apply,W_true ((h' hx hy he).mpr hw)]
    rw [bandBit,indicator_of_notMem hw,W_false (mt (h' hx hy he).mp hw)]
  intro hx
  rw [hv hx.1 hy,add_eq_left]
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hz] with z h' he
  exact W_false (h' hx hy he)

omit b d in
lemma geometry (hw : σ l < w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) :
    ∀ᵐ i,Last p l w i := by
  filter_upwards [hu,volume.ae_ne w,c.blocks.blocks.interior,c.blocks.blocks.above_edge hw hu]
    with i hi hn hv ht
  exact ⟨hn,fun h => hi h.1 h.2,fun h => ⟨(ht h).1,(hv (hw.trans h)).2.2.1⟩⟩

omit d in
lemma strip_degrees (hw : σ l < w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) :
    ∀ᵐ v:Pair, v.1∈J g l ∪ E₁ l w → v.2∈E₁ l w → N h v.1 v.2=1-q g := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ae_before (shell_pins a b c hw hu),measurePreserving_fst.quasiMeasurePreserving.ae
    (geometry a c hw hu)] with v hv hg hx hy
  rw [show q g=(lowerCut g:ℝ) from rfl,← ResetData.length]
  apply measureReal_congr
  filter_upwards [hv,volume.ae_ne (lowerCut g)] with z hz he
  rcases hx with hx|hx
  · rcases lt_or_gt_of_ne he with h|h
    · exact iff_of_false (hz.stop h hx.1) h.not_gt
    exact iff_of_true (hz.late h hx hy.1) h
  rcases lt_or_gt_of_ne he with h|h
  · exact iff_of_false (hz.stop h (hq.trans hx.1)) h.not_gt
  refine iff_of_true ?_ h
  by_contra hn
  have he := ((hz.P h hx.1 (hq.trans hy.1)).mp hn).2
  rw [(hg.base hx).1] at he
  exact he.not_gt hy.1

#print axioms inner_degrees
#print axioms band_degrees
#print axioms strip_degrees
end Colouring.Continuum.Residual.Arms.Swap
