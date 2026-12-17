module

public import TreeTransportPremium
public import StrictWeightedInsertion
public import TreeWeightedBridge
public import SharpWeightedFinal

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

include a b c
theorem transport_at (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Transport (residual g l) r (parent f g h l) := by
  have d := regime a b c
  have hq := (child_gap a c.blocks).1
  have hu := upos a.term.sel
  have ha := residual_alt hq a.flat.alt
  obtain ⟨hl,hh⟩ := residual_pins a b c d hr
  refine ⟨residual_meas hq a.flat.meas,ha,response a b c d hr,hl,hh,?_,hp,
    rank_small a b c d hr,cut_short a b c d,?_,?_,?_,?_,?_,support_of_pinned ha hp hl,
    low_rows a b c d hr,⟨_,stationary a b c d hr⟩,moved a b c d hr hp,
    mean a b c,euler a b c,exchange a b c⟩
  · rw [length_a f h l hu]
    exact div_pos (sub_pos.mpr hq) hu
  · rw [length_a f h l hu,length_c,div_mul_eq_mul_div,hr]
  · rw [length_a f h l hu,div_mul_eq_mul_div,(cuts a b c d).1]
    rfl
  · rw [length_a f h l hu,div_pow,div_mul_eq_mul_div,← raw_mass a c]
    rfl
  · rw [length_a f h l hu,div_pow,div_mul_eq_mul_div,← (areas a b c d).1]
    rfl
  rw [length_a f h l hu,div_pow,div_mul_eq_mul_div,← (areas a b c d).2]
  rfl

theorem transport :
    ∃ r:I,0<r ∧ Strip.L g l*(r:ℝ)=cRank g l ∧
      Transport (residual g l) r (parent f g h l) := by
  have hd := (regime a b c).phase
  obtain ⟨r,hp,hr⟩ := normalize hd.pos hd.size
  exact ⟨r,hp,hr,transport_at a b c hp hr⟩

theorem top_excess {r:I} (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    (parent f g h l).a^3*WeightedLayer.excess (residual g l) r=(parent f g h l).slack ∧
      0≤(parent f g h l).slack :=
  ⟨(transport_at a b c hp hr).exact,slack a b c (guest_trial a b c (regime a b c))⟩

#print axioms transport_at
#print axioms transport
#print axioms top_excess
end Colouring.Continuum.Residual.Arms.Swap
