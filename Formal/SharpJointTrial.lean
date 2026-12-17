module

public import TreeSegmentReady
public import StrictLiftGift

@[expose] public section


/-! W16. Strict room on the added outgoing section, in the coordinates
of the normalized child. The transposed ordered comparison has no gain
on this entire low interval, including when either cut comes first. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large WeightedLayer Localize.Child

theorem Localize.Given.other_room {N z h e κ H i j A B:ℝ}
    (a: Localize.Given N z h e κ H i j A B) : 0.065 < h*j/(j+z) := by
  rw [lt_div_iff₀ (add_pos a.jp a.zp)]
  rcases le_total j 0.25 with h'|h'
  · have hh:0.09<h := by linarith only [a.height_quarter h',a.midpoint,a.ga,a.narrow]
    linarith only [mul_lt_mul_of_pos_right hh a.jp,a.jmin,a.narrow]
  linarith only [mul_lt_mul_of_pos_right a.high a.jp,h',a.narrow]

namespace Arms.Swap
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def ShortGap (f:Rule) (r:I) :=
  ∀ᵐ z:I, z<lowerCut (flipOuter f) →
    (upperTrace (flipOuter f) z:ℝ)+(plateauRank f:ℝ)<1+(r:ℝ)

theorem Ready.trace_low (d:Ready f r) {x:I}
    (hx:(x:ℝ)<(r:ℝ)+plateauLength (flipOuter f)) : upperTrace f x≤plateauRank f := by
  by_contra! h
  obtain ⟨y,hy,hy',he⟩:=choose_rank h d.fit.bounds
  exact hy'.not_ge (le_of_lt_inverseTrace d.fit.alt (hx.trans_le (he.2 hy).1))

theorem Ready.gift_zero (d:Ready f r) (hgap:ShortGap f r) {x:I}
    (hx:(x:ℝ)<(r:ℝ)+plateauLength (flipOuter f)) : Lift.gift (flipOuter f) r x=0 := by
  have he : (upperTrace f x:ℝ)≤plateauRank f := d.trace_low hx
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
  filter_upwards [hgap] with z hz hy
  change max ((upperTrace f x:ℝ)-q f+((upperTrace (flipOuter f) z:ℝ)-t f)-
    (1+(r:ℝ)-t f-q f)) 0=0
  exact max_eq_right (by linarith only [he,hz hy])

include a b c
theorem forward_gap (hr:Strip.L g l*(r:ℝ)=cRank g l) (v:forwardCaps g l) :
    ShortGap (residual g l) r := by
  have hd:0<dil g l := div_pos (sub_pos.mpr (child_gap a c.blocks).1) (upos a.term.sel)
  have he:=(parameters a b c).other_room
  obtain ⟨hl,_,hz⟩:=shifted a b c hr
  have ht:=v.short
  unfold projL plateauLength at ht
  filter_upwards [(raw_low a b c hr).2] with z hz' h
  apply lt_of_mul_lt_mul_left _ hd.le
  change dil g l*((upperTrace (flipOuter (residual g l)) z:ℝ)+plateauCut (residual g l))<_
  have hw:=hz' h
  rw [WeightedLayer.rise,show q (flipOuter (residual g l))=t (residual g l) from rfl] at hw
  linarith only [he,hl,ht,hz,hw]

theorem reverse_gap (hr:Strip.L g l*(r:ℝ)=cRank g l) (v:reverseCaps g l) :
    ShortGap (flipOuter (residual g l)) r := by
  have hd:0<dil g l := div_pos (sub_pos.mpr (child_gap a c.blocks).1) (upos a.term.sel)
  have he:=(parameters a b c).high
  obtain ⟨_,hl,hz⟩:=shifted a b c hr
  have ht:=v.short
  unfold projR plateauLength K at ht
  filter_upwards [(raw_low a b c hr).1] with z hz' h
  apply lt_of_mul_lt_mul_left _ hd.le
  change dil g l*((upperTrace (residual g l) z:ℝ)+plateauCut (flipOuter (residual g l)))<_
  have hw:=hz' h
  unfold WeightedLayer.rise K at hw
  linarith only [he,hl,ht,hz,hw]

#print axioms Ready.gift_zero
#print axioms forward_gap
#print axioms reverse_gap
end Arms.Swap
end Colouring.Continuum.Residual
