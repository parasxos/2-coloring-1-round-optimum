module

public import TreeSplitGain
public import TreeSplitLast

@[expose] public section


/-! A09. A pure block at an optimum has strictly negative split
gain. An optimal division of two adjacent blocks has equal lengths. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

lemma Division.two {x : I} (hx : d < x) (hx' : x < r) :
    Division (Ioo x r) (Ioo d x) r d :=
  ⟨measurableSet_Ioo,measurableSet_Ioo,Ioo_subset_Ioo hx.le le_rfl,
    Ioo_subset_Ioo le_rfl hx'.le,disjoint_left.mpr fun _ h h' => h.1.not_gt h'.2⟩

lemma halve (hr : d < r) : ∃ x : I, d < x ∧ x < r ∧ 2*(x:ℝ) = (d:ℝ)+r := by
  have he : (d:ℝ) < r := hr
  refine ⟨⟨((d:ℝ)+r)/2,by linarith only [he,d.2.1],by linarith only [he,r.2.2]⟩,?_,?_,?_⟩
  · change (d:ℝ) < ((d:ℝ)+r)/2
    linarith only [he]
  · change ((d:ℝ)+r)/2 < (r:ℝ)
    linarith only [he]
  change 2*(((d:ℝ)+r)/2) = _
  ring

lemma pos {x y : I} (h : x < y) : 0 < volume.real (Ioo x y) := by
  rw [massIoo h.le]
  exact sub_pos.mpr h

theorem Block.negative (b : Block g h r d) (a : Endpoint f g e X s m)
    (hd : σ (firstLow f) ≤ d) (hr : d < r) (ho : Optimal 0 h) :
    adjust g r d 1 < 0 := by
  obtain ⟨x,hx,hx',_⟩ := halve hr
  have t₀ := Division.two hx hx'
  have hv := lt_of_le_of_ne (val_max b.meas ho (t₀.cut_meas g b.meas))
    (b.strict a t₀ hd hr (pos hx') (pos hx) (.inl ho))
  have hs := sub_neg.mpr hv
  rw [b.ordinary a t₀ hd] at hs
  exact neg_of_mul_neg_right hs (mul_pos (pos hx') (pos hx)).le

theorem Block.equal (b : Block g h r d) (a : Endpoint f g e X s m)
    (hd : σ (firstLow f) ≤ d) {x : I} (hx : d < x) (hx' : x < r)
    (ho : Optimal 0 (cut g h r (Ioo x r) (Ioo d x))) : (x:ℝ)-d = (r:ℝ)-x := by
  have t₀ := Division.two hx hx'
  have hr := hx.trans hx'
  have hv := lt_of_le_of_ne (val_max (t₀.cut_meas g b.meas) ho b.meas)
    (b.strict a t₀ hd hr (pos hx') (pos hx) (.inr ho)).symm
  have hs := sub_pos.mpr hv
  rw [b.ordinary a t₀ hd] at hs
  have hp := pos_of_mul_pos_right hs (mul_pos (pos hx') (pos hx)).le
  obtain ⟨y,hy,hy',he⟩ := halve hr
  have t₁ := Division.two hy hy'
  have hmid := sub_le_sub (val_max (t₀.cut_meas g b.meas) ho (t₁.cut_meas g b.meas))
    (le_refl (value h 1))
  rw [b.ordinary a t₀ hd,b.ordinary a t₁ hd] at hmid
  have ht := le_of_mul_le_mul_right hmid hp
  rw [massIoo hy.le,massIoo hy'.le,massIoo hx.le,massIoo hx'.le] at ht
  have hz : ((x:ℝ)-y)^2 ≤ 0 := by
    rw [show (y:ℝ)=((d:ℝ)+r)/2 by linarith only [he]] at ht ⊢
    linarith only [ht]
  have hg := sq_eq_zero_iff.mp (le_antisymm hz (sq_nonneg _))
  linarith only [hg,he]

lemma optimal_ae (hh : Measurable h) (hk : Measurable k) (ho : Optimal 0 h) (he : h =ᵐ[volume] k) :
    Optimal 0 k := by
  have hv : value k 1-value h 1 = 0 := by
    rw [int_val hh hk Bounded.one]
    apply integral_eq_zero_of_ae
    filter_upwards [he] with v hv
    have he' : bits k v = bits h v := by
      cases h' : k v <;> simp [bits,event,indicator,hv,h']
    rw [he',sub_self,mul_zero,zero_mul]
    rfl
  rw [plain hh,plain hk] at hv
  intro u hu
  refine le_trans ?_ (ho u hu)
  simp only [point,tilt,agreement_event hh,agreement_event hk]
  unfold mean event
  unfold M event at hv
  linarith only [hv]

#print axioms Block.equal
end Colouring.Continuum.Strip.Split

namespace Colouring.Continuum.Endpoint
open Strip ZPlateau

theorem strict_b {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m) :
    u f*bCut f < u f*(q f-t f)+area (flipOuter f)-area f := by
  let b := Base.initial a
  obtain ⟨r,hr,hv⟩ := b.blocks.last
  have he : σ (bRank f) < r := by
    change 1-(bRank f:ℝ) < (r:ℝ)
    linarith only [hr,show 0 < bCut f from a.active.bpos]
  have hd := unitInterval.symm_le_symm.mpr a.b_first
  have hs := (b.last_block a hr hv).negative a hd he b.opt
  rw [Split.adjust_one a hd he.le] at hs
  have hu : (r:ℝ) - (σ (bRank f):ℝ) = bCut f := by
    change (r:ℝ) - (1-(bRank f:ℝ)) = _
    linarith only [hr]
  rw [hu] at hs
  linarith only [hs]

#print axioms strict_b
end Colouring.Continuum.Endpoint
