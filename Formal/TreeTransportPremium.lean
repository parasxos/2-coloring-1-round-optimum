module

public import TreeTransportCuts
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

open Colouring.Weighted

lemma length_a (f h:Rule) (l:I) (hp:0<u g) :
    (parent f g h l).a=Strip.L g l/u g := by
  rw [height_id,Parent.a,parent]
  dsimp only
  field_simp

lemma length_c (f h:Rule) (l:I) :
    (parent f g h l).c=cRank g l/u g := by
  rw [Parent.c,parent,cRank,add_div]

include a b c d
lemma premium_map :
    ∀ᵐ x:I,
      bonus g l (citizen g h l (ι g l x)) =
        (u g)^3*premium (residual g l) (parent f g h l).a
          (parent f g h l).z (parent f g h l).c x := by
  have hp := upos a.term.sel
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem hq,rows a b c d] with x hx hw
  have h₀ : bandBit g l (ι g l x)=(Iio (lowerCut (residual g l))).indicator (1:I→ℝ) x := by
    have hh := ι_H (r:=lowerCut (residual g l)) hq (cuts a b c d).1 hx
    by_cases h : x<lowerCut (residual g l)
    · rw [bandBit,indicator_of_mem (hh.mpr h),indicator_of_mem (show x∈Iio _ from h)]
      rfl
    rw [bandBit,indicator_of_notMem (mt hh.mp h),indicator_of_notMem (show x∉Iio _ from h)]
  have he : (∫ i in J g l,incomingTrace g l (ι g l x,i))=
      Strip.L g l*Action.row (WeightedLayer.selected (residual g l)) x := hw.1
  simp only [bonus,citizen,he,hw.2.2,h₀,premium,length_a f h l hp,length_c]
  change _=(u g)^3*(Strip.L g l/u g*(Large.gap g/u g)*(cRank g l/u g)*_+
    (Large.gap g/u g)^2*(cRank g l/u g)*_)
  field_simp

theorem stationary (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Stationary (residual g l) (1-(r:ℝ)) (parent f g h l).a (parent f g h l).z
      (parent f g h l).c (bound f g l/(u g)^3) := by
  have hp := upos a.term.sel
  have hq := (child_gap a c.blocks).1
  have h₀ := scaled_action a b c d ((charge hr).trans (one_price g).symm)
  filter_upwards [ι_mem hq,ι_ae hq (resident a b c d),h₀,premium_map a b c d] with x hx hv he hm
  rw [← hv hx,← he,hm,eq_div_iff (pow_pos hp 3).ne',add_mul]
  congr 1
  · rw [length_a f h l hp]
    field_simp
  ring

lemma cut_short : lowerCut (residual g l)<1 := by
  have hp : β g l<Strip.L g l := by
    linarith only [c.total,α_pos c,c.pos,height_id g l]
  rw [← (cuts a b c d).1] at hp
  change q (residual g l)<(1:ℝ)
  exact lt_of_mul_lt_mul_left (show Strip.L g l*q (residual g l)<Strip.L g l*(1:ℝ) by
    rw [mul_one];exact hp) (sub_nonneg.mpr (child_gap a c.blocks).1.le)

lemma rank_small (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    r≤lowerCut (residual g l) := by
  apply le_of_mul_le_mul_left (a:=Strip.L g l) _ (sub_pos.mpr (child_gap a c.blocks).1)
  change Strip.L g l*(r:ℝ)≤Strip.L g l*q (residual g l)
  rw [hr,(cuts a b c d).1]
  exact c.right.le

omit a b c d in
private lemma transfer_scalar (D:Parent) (x:ℝ)
    (hx : x+D.a*D.z*D.c*(1-D.β/D.a)+D.z^2*D.c =
      D.k*D.a^2+D.S-D.z*D.U-D.z^2*D.β+D.z*D.c*(D.a+D.z))
    (ha : 0<D.a) : D.transfer x=0 := by
  have hh : D.a*D.z*D.c*(D.β/D.a)=D.z*D.c*D.β := by field_simp
  rw [mul_sub,mul_one,hh] at hx
  unfold Parent.transfer Parent.v
  rw [show D.a=1+D.h from rfl,Parent.c]
  unfold Parent.k Parent.a Parent.c at hx
  linarith only [hx]

theorem moved (hr:Strip.L g l*(r:ℝ)=cRank g l) (hp:0<r) :
    let D:=parent f g h l
    D.transfer (D.a^3*Tree.actionScore (1-(r:ℝ)) (residual g l) (Tree.bottom (residual g l)))=0 := by
  let D := parent f g h l
  have hu := upos a.term.sel
  have ha : 0<D.a := by rw [length_a f h l hu];exact div_pos (sub_pos.mpr (child_gap a c.blocks).1) hu
  have hv := lower_charge (residual_meas (child_gap a c.blocks).1 a.flat.meas)
    (residual_alt (child_gap a c.blocks).1 a.flat.alt) hp (rank_small a b c d hr)
    (low_rows a b c d hr) (stationary a b c d hr)
  have he : D.β/D.a=q (residual g l) := by
    rw [div_eq_iff ha.ne',length_a f h l hu,show D.β=β g l/u g from rfl,← (cuts a b c d).1]
    ring
  refine transfer_scalar D _ ?_ ha
  rw [he,hv]
  rw [bound,length_a f h l hu,length_c]
  unfold Parent.S Parent.k D parent price
  dsimp only
  field_simp
  <;> ring

#print axioms stationary
#print axioms moved
end Colouring.Continuum.Residual.Arms.Swap
