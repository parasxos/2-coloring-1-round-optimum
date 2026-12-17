module

public import TreeTransportFields
public import StrictWeightedSupport
public import TreeWeightedBridge
public import SharpSupportParent

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian WeightedLayer
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

lemma normalize {z:ℝ} (hz:0<z) (hs:z≤Strip.L g l) :
    ∃ r:I,0<r ∧ Strip.L g l*(r:ℝ)=z := by
  have hp := hz.trans_le hs
  have hu := div_pos hz hp
  exact ⟨⟨z/Strip.L g l,hu.le,(div_le_one hp).mpr hs⟩,hu,mul_div_cancel₀ z hp.ne'⟩

private lemma cut_of_row {k:Rule} {A:I→ℝ} {z:ℝ} (hq:lowerCut g<σ l)
    (hz:0<z) (hs:z≤Strip.L g l)
    (ha:Alternating k) (hr:0<r) (hp:Pinned k r)
    (he:∀ᵐ x:I,A x=Strip.L g l*Action.row (WeightedLayer.selected k) x)
    (hf:∀ᵐ x:I,ι g l x∈H g l z → 0<A x)
    (hn:∀ᵐ x:I,ι g l x∉H g l z → A x=0) :
    Strip.L g l*q k=z := by
  obtain ⟨w,_,hw⟩ := normalize hz hs
  have hl : 0<Strip.L g l := sub_pos.mpr hq
  suffices hh : lowerCut k=w by rw [q,hh,hw]
  rcases lt_trichotomy (lowerCut k) w with h|h|h
  · obtain ⟨x,hx,hx',hi,h₁,h₂⟩ := choose_rank h ((ι_mem hq).and (he.and hf))
    have ht := h₂ ((ι_H hq hw hi).mpr hx')
    rw [h₁,inactive ha hx,mul_zero] at ht
    exact (lt_irrefl _ ht).elim
  · exact h
  obtain ⟨x,hx,hx',hi,h₁,h₂,h₃⟩ := choose_rank h
    ((ι_mem hq).and (he.and (hn.and (support_of_pinned ha hr hp))))
  have ht := h₂ (mt (ι_H hq hw hi).mp hx.not_gt)
  exact ((mul_pos hl (h₃ hx')).ne' (h₁.symm.trans ht)).elim

include a b c d
theorem cuts : Strip.L g l*q (residual g l) = β g l ∧
    Strip.L g l*t (residual g l) = α g l := by
  have hq := (child_gap a c.blocks).1
  have hal := residual_alt hq a.flat.alt
  obtain ⟨r,hr,h₀⟩ := normalize d.phase.pos d.phase.size
  obtain ⟨hl,hu⟩ := residual_pins a b c d h₀
  constructor
  · refine cut_of_row (A:=fun x => P₀ g l (ι g l x)) hq (β_pos a c) (β_cap ..)
      hal hr hl ((rows a b c d).mono fun _ h => h.1) ?_ ?_
    · filter_upwards [ι_ae hq (left_arm a b c)] with x he hx
      linarith only [(he hx).2,d.phase.alpha]
    filter_upwards [ι_mem hq,ι_ae hq (ae_fwd (in_region a b c d))] with x hx he hn
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [he] with y hy hv
    exact indicator_of_notMem (show (ι g l x,y)∉{v |inDeg g v≤l} from fun h =>
      hn (hy hx hv h).1) _
  refine cut_of_row (A:=fun x => kLength g l (ι g l x)) hq (α_pos c) (α_cap ..)
    (flipOuter_alt hal) hr hu ((rows a b c d).mono fun _ h => h.2.1) ?_ ?_
  · filter_upwards [ι_ae hq (right_arm a b c)] with x he hx
    linarith only [(he hx).2,c.right]
  filter_upwards [ι_mem hq,ι_ae hq (ae_rev (out_region a b c d))] with x hx he hn
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [he] with y hy hv
  exact indicator_of_notMem (show (y,ι g l x)∉{v |outDeg g v≤l} from fun h =>
    hn (hy hv hx h).2) _

lemma low_rows (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    ∀ᵐ x:I,x<r → Action.row (WeightedLayer.selected (residual g l)) x = 1-q (residual g l) ∧
      Action.col (WeightedLayer.selected (residual g l)) x = 0 := by
  have hq := (child_gap a c.blocks).1
  have hl : 0<Strip.L g l := sub_pos.mpr hq
  filter_upwards [ι_mem hq,ι_ae hq (no_column a b c d),ι_ae hq d.levels,rows a b c d]
    with x hx hv hw he hh
  have h₀ := (ι_H hq hr hx).mpr hh
  constructor
  · apply mul_left_cancel₀ hl.ne'
    rw [← he.1,(hw h₀).1,mul_sub,mul_one,(cuts a b c d).1,β,sub_sub_cancel]
  apply mul_left_cancel₀ hl.ne'
  rw [← he.2.2,hv (d.phase.sb h₀),mul_zero]

#print axioms cuts
#print axioms low_rows
end Colouring.Continuum.Residual.Arms.Swap
