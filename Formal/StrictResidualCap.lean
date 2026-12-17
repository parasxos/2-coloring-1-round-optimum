module

public import StrictCrossStop
public import LargeBoundary

@[expose] public section


/-! R09. A single full row bounds the exterior incoming length by u, directly on the original optimizer. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (hl : edge g<σ l)


include a
lemma no_extra (ha : area f=0) {x:I} (hx : lowerCut g<x) : exc g x=0 := by
  have he : {z | z<lowerCut g ∧ x<upperTrace g z} ≤ᵐ[volume] (∅ : Set I) := by
    filter_upwards [CrossStrip.pins a ha] with z hz h
    exact (hx.not_ge (h.2.le.trans_eq (hz h.1).2)).elim
  exact le_antisymm ((len_ae he).trans_eq measureReal_empty) measureReal_nonneg

omit a in
lemma ri_bd (hg : Measurable g) (l : I) : Bounded (ri g l) :=
  row_bd (incoming_bd hg l) _ _

omit a in
lemma prior_vs_cost (hg : Measurable g) (ha : Alternating g) (hw : w<σ l) (y:I) :
    ri g l y ≤ forward g (σ l) (w,y) := by
  refine setIntegral_mono_on ((incoming_bd hg l).comp
    (measurable_const.prodMk measurable_id)).int.integrableOn
    ((U_bd hg).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).int.integrableOn measurableSet_Ioo ?_
  intro z _
  by_cases h : inDeg g (y,z) ≤ l
  · change _ ≤ 1-Hessian.W g w y z
    rw [Hessian.W_false (show g (w,y,z)≠true from fun h' => cut_high (flipOuter_alt ha) h hw h'),sub_zero]
    exact (ind_box _ _).2
  rw [incomingTrace,indicator_of_notMem (show (y,z)∉{v | inDeg g v ≤ l} from h)]
  exact U_nn _ _

include b
lemma prior_le (ha : area f=0) (hp : 0<rows g l) :
    ∀ᵐ y:I, y∈J g l → ri g l y ≤ u g := by
  have he : volume (F g l) ≠ 0 := by
    intro hh
    have hh' : rows g l = 0 := by rw [rows,measureReal_def,show volume _ = 0 from hh]; rfl
    exact hp.ne' hh'
  have hr := a.term.sel.response
  rw [Measure.volume_eq_prod] at hr
  obtain ⟨x,hx,hx',hf⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae he
    (ae_restrict_of_ae ((price_high a).and (Measure.ae_ae_of_ae_prod hr)))
  filter_upwards [ae_rev hf,ae_rev (ae_after (OneFlat.low_vanish a b))] with y hy hv hY
  obtain ⟨w,hw,hw',hs,h₀⟩ := choose_rank (row_full a.flat.alt hx hY) (hy.and hv)
  have hn := hx' w (hw'.trans_le (σ l).2.2)
  rw [no_extra a ha hx.1.1,add_zero] at hn
  have ho : q g ≤ D g w y := by
    have h₀ : 1 ≤ N g x w + D g w y :=
      le_of_not_gt fun h => hw.not_ge (threshold_of_bit a.flat.alt (hs.mpr h))
    linarith only [hn,h₀]
  have hj : Bounded (fun z:I => bits g (w,y,z)) := (Collapse.bbits a.flat.meas).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hc : (∫ z, bits g (w,y,z)) ≤ 1-t g-forward g (σ l) (w,y) := by
    refine out_ceiling hj hj (fun _ => (bits_bounds g _).2) le_rfl ?_
    filter_upwards [h₀] with z hz
    exact ⟨fun _ => rfl,fun h => Hessian.W_false (hz (a.term.sel.orient.trans_lt hY.1) h)⟩
  rw [Collapse.int_out a.flat.meas (w,y)] at hc
  change D g w y ≤ _ at hc
  unfold u
  linarith only [hc,ho,prior_vs_cost a.flat.meas a.flat.alt hw' y]

#print axioms prior_le


end Colouring.Continuum.Residual
