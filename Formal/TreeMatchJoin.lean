module

public import TreeMatchInduct
public import TreeMatchActive
public import StrictMatchWide
public import StrictMatchNarrow

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

/-! K05 through K09 on the actual normalized residual. -/

include a b c
theorem small_gap (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    matchD g l/matchK g l<0.30 ∧
    Step.coreD (residual g l)/Step.coreK (residual g l) r<0.30 := by
  have hw:=Step.wide_of a.term.sel (source a b c hp hr)
  have he:=narrow_gap a b c hp hr (extension a b c) hw
  exact ⟨he, (scale_core a b c hp hr).2.2.2.trans_lt he⟩

theorem actual_area (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    0<WeightedLayer.total (residual g l) :=
  pos_of_mul_pos_right (((rise_lengths a b c hp hr).1).trans_gt
    (positive_area a b c)) (sq_nonneg _)

theorem necessary (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hstep:Step.Advance (residual g l) r) :
    let k:=residual g l
    ∃ v:ℝ, 0≤v ∧ v≤Step.coreF k r ∧ Step.coreF k r-v≤Step.distance k r ∧
       Step.active k r v (z g/dil g l) ∧ Step.narrow k r v := by
  obtain ⟨v,d,_,he⟩:=Lift.forward_only a b c hp hr
  have hs:=source a b c hp hr
  have ht:=no_large_b a b c hp hr hs.pins.state v d (Lift.short_forward a b c hp hr v d)
  have hi:=Step.initial hs d he ht
  have hb:0<plateauLength (flipOuter (residual g l)):=sub_pos.mpr d.fit.top
  obtain ⟨u,w,p',hc,hx⟩:=Step.advance hs (Lifting.stable a b c hr)
    (actual_area a b c hp hr) hb hstep hi
  exact ⟨w,w.2.1,hc.size,hx, active_pair a b c hp hr hc,
    Step.narrow_of a.term.sel hs hc (small_gap a b c hp hr).2.le⟩

#print axioms necessary
end Colouring.Continuum.Residual.Arms.Swap
