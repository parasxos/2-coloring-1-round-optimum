module

public import TreeSegmentMin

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
abbrev reset (f:Rule) := terminalRule f (resume f)
lemma reset_meas : Measurable (reset f) := terminal_meas d.meas d.alt _
lemma reset_alt : Alternating (reset f) := terminal_alt d.alt d.m_lt

lemma narrow {x:I} (hx:(x:ℝ)<1-δ) : upperTrace (flipOuter f) x ≤ resume f := by
  by_contra! h
  obtain ⟨y,hy,hy',he⟩:=choose_rank h d.edge'
  have ht:=(he hy)
  exact hy'.not_ge (le_of_lt_inverseTrace (flipOuter_alt d.alt) (by linarith only [ht,hx]))

lemma right_edge : ∀ᵐ v:I×I, v.1<lowerCut (flipOuter f) → resume f<v.2 → v.2<1 →
    threshold (flipOuter f) v=upperTrace (flipOuter f) v.1 := by
  let k:=flipOuter f
  have ha:=flipOuter_alt d.alt
  have he := d.response.flip
  have hw := (show ∀ᵐ p:I×I,∀ᵐ y:I,k (p.1,y,p.2)=true ↔
      (inDeg k (p.1,y):ℝ)+outDeg k (y,p.2)≤1-(r:ℝ) from by
    have mp:MeasurePreserving (fun p:(I×I)×I=>(p.1.1,p.2,p.1.2)) volume volume :=
      ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
    have hh:=mp.quasiMeasurePreserving.ae (show ∀ᵐ v:T,_ from he)
    rw [Measure.volume_eq_prod] at hh
    exact Measure.ae_ae_of_ae_prod hh)
  filter_upwards [hw,measurePreserving_fst.quasiMeasurePreserving.ae
    ((ae_fwd he.out_positive_le).and d.low')] with p hp hh hv hi hi'
  refine le_antisymm (threshold_le_upperTrace _ _ hi') (le_of_not_gt fun h=>?_ )
  obtain ⟨b,hb,hb',hu,ht⟩:=choose_rank h (hp.and hh.1)
  have he : (b:ℝ)<1-δ := (show (b:ℝ)<upperTrace k p.1 from hb').trans_le (hh.2 hv)
  have h₀ : (outDeg k (p.1,b):ℝ)≠0 := fun h₀=>hb'.not_ge (le_of_outDeg_zero ha h₀)
  apply hb.not_ge
  apply threshold_of_bit ha
  apply hu.mpr
  erw [after_zero_above ha ((d.narrow he).trans_lt hi) 0,add_zero]
  exact ht h₀

omit d in
lemma fix_of (hf:Measurable f) (ha:Alternating f) {m:I}
    (hm:lowerCut f < m) (mt:m < 1) (hc:∀ᵐ y:I,y<lowerCut f → upperTrace f y ≤ m)
    (he:∀ᵐ p:I×I,p.1<lowerCut f → m<p.2 → p.2<1 → threshold f p=upperTrace f p.1) :
    ∀ᵐ v:T,v.1<lowerCut f → terminalRule f m v=f v := by
  have mp : MeasurePreserving (fun v:T=>(v.1,v.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  filter_upwards [mp.quasiMeasurePreserving.ae he,
    measurePreserving_fst.quasiMeasurePreserving.ae hc,threshold_ae hf ha,
    mp.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      (volume.ae_ne (1:I)))] with v hp hh hv hn hx
  have h₁:v.2.2<1:=lt_of_le_of_ne v.2.2.2.2 hn
  have h₂:extendAt f m v.1 v.2.2=threshold f (v.1,v.2.2) := by
    simp only [extendAt,ite_eq_right (hx.trans hm).not_gt]
    split
    · exact (hp hx (by assumption) h₁).symm
    rfl
  have h₃:= (threshold_le_upperTrace f v.1 h₁).trans (hh hx)
  have h₄:=h₃.trans_lt mt
  rw [terminalRule,h₂,clampAt,ite_eq_right h₄.ne,min_eq_left h₃]
  exact hv.symm

lemma fix : ∀ᵐ v:T,v.1<lowerCut f → reset f v=f v :=
  fix_of d.meas d.alt d.qm d.m_lt (d.low.mono fun _ h h' => (h h').trans (d.room.le.trans d.m_ge))
    (d.edge.mono fun _ h h' hu _=>h h' hu)

lemma fix' : ∀ᵐ v:T,v.1<lowerCut (flipOuter f) → flipOuter (reset f) v=flipOuter f v := by
  rw [show flipOuter (reset f)=terminalRule (flipOuter f) (resume f) from (terminal_symm f _).symm]
  refine fix_of (flipOuter_meas d.meas) (flipOuter_alt d.alt) d.tm d.m_lt ?_ d.right_edge
  filter_upwards [d.low'] with y hy hx
  exact (hy hx).trans d.m_ge

#print axioms fix'
end Segment
end Colouring.Continuum.WeightedLayer
