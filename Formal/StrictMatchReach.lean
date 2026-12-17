module

public import StrictMatchSource

@[expose] public section


/-! K05. Exact low row thresholds at every regular upper rank. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open WeightedLayer (ordered_reach spectator_lb rise)
variable (c:Source f r)
include c
lemma Source.attain :
    ∀ᵐ p:I×I,p.1<lowerCut f → cEdge f r<p.2 →
      threshold f p=upperTrace f p.1 := by
  obtain ⟨ρ,hρ,hb⟩:=c.cap
  obtain ⟨π,hπ,hc⟩:=c.low
  have ha:=c.pins.state.alt
  have hs:=c.pins.state.sign
  have hr:=c.pins.state.pos
  have hq:=c.pins.state.left
  have hf:=c.pins.state.meas
  have hh : WeightedLayer.total (flipOuter f)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [c.pins.flat] with x hx h
    rw [WeightedLayer.rise,(hx h).2,q,sub_self]; rfl
  let d:=coreF f r
  have hp:0<d:=sub_pos.mpr c.pins.state.right
  have hl:0<t f-r-WeightedLayer.total (flipOuter f)/ρ:=by rw [hh,zero_div,sub_zero]; exact hp
  have hd:d<q f-r:=sub_lt_sub_right (show t f<q f from c.pins.order) _
  have hd':d<t f-r+ρ:=lt_add_of_pos_right _ hρ
  have he:(q f-r)*d<q f*(t f-r-WeightedLayer.total (flipOuter f)/ρ)+π:=by
    rw [hh,zero_div,sub_zero]
    exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_right
      (sub_lt_self _ (show (0:ℝ)<r from hr)) hp) hπ
  have hv := ordered_reach hf ha hs hr hq hb hl hπ hρ hd he hc
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd hv),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd (spectator_lb ha hs)),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
    with p hu h₀ hn hx hy
  refine le_antisymm (threshold_le_upperTrace f p.1 (lt_of_le_of_ne p.2.2.2 hn)) (le_of_not_gt ?_)
  intro ht
  obtain ⟨y,h₁,h₂,hu,hl,hb,hn⟩ :=
    choose_rank ht (hu.and (h₀.and (hb.and (volume.ae_ne (lowerCut f)))))
  have hd₀ : d<D f p.1 y := by
    rcases lt_or_gt_of_ne hn with h|h
    · have hp := hb h
      rw [WeightedLayer.rise, coreK] at hp
      have hh := hl h
      rw [tailWidth] at hh
      linarith only [hd',hp,hh]
    have hh : 0<D f p.1 y := lt_of_le_of_ne (inDeg (flipOuter f) (y,p.1)).2.1
      fun e => h₂.not_ge (le_of_outDeg_zero ha e.symm)
    exact hu hx h hh
  have hm' : 1-(p.2:ℝ)<D f p.1 y :=
    lt_trans (show 1-(p.2:ℝ)<d from by
      have he : 1+(r:ℝ)-t f < (p.2:ℝ) := c.edge.symm.trans_lt hy
      unfold d coreF; linarith only [he]) hd₀
  exact h₁.not_ge (threshold_of_bit ha (Residual.Arms.last_bit ha hm'))


lemma Source.exterior : ∀ᵐ v:T,v.1<lowerCut f → cEdge f r<v.2.2 →
    (f v=true ↔ v.2.1<upperTrace f v.1) := by
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  filter_upwards [mp.quasiMeasurePreserving.ae c.attain,
    at_first (Terminal.graph_null (upperTrace_mono c.pins.state.alt).measurable)]
    with v he hh hx hy
  rw [← he hx hy]
  exact ⟨fun h => lt_of_le_of_ne (threshold_of_bit c.pins.state.alt h)
    (by rw [he hx hy];exact hh),bit_of_lt c.pins.state.alt⟩

lemma Source.upper : ∀ᵐ w:I,cEdge f r<w → ∀ ξ:I, ξ < lowerCut f → ∀ z:I, 0<z →
    f (z,ξ,w)=true := by
  filter_upwards [ae_rev c.attain] with w hw he ξ hξ z hz
  obtain ⟨x,hx,hx',hs⟩:=choose_rank (lt_min hz (c.pins.state.pos.trans c.pins.state.left)) hw
  obtain ⟨hxz,hxq⟩:=lt_min_iff.mp hx'
  exact Bool.le_iff_imp.mp (c.pins.state.alt hxz.le le_rfl le_rfl)
    (bit_of_lt c.pins.state.alt ((hξ.trans_le (lowerCut_le_upperTrace _ hx)).trans_eq (hs hxq he).symm))

#print axioms Source.attain
#print axioms Source.upper

end Colouring.Continuum.Residual.Arms.Step


