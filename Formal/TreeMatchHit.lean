module

public import TreeMatchVacant

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData pairValue)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k:Rule} {r x y l : I} {p:Blocks} {π:ℝ}

/-! K08. An active pair exists because the clipped area is positive.
All its incoming and outgoing actions are unchanged by the reset. -/

namespace Source
variable (a:Source g r)
include a

lemma reach :
    ∀ᵐ v:Pair,v.1<lowerCut g → lowerCut g<v.2 → 0<D g v.1 v.2 → coreF g r<D g v.1 v.2 := by
  obtain ⟨ρ,hρ,hc⟩:=a.cap
  obtain ⟨π,hπ,ht⟩:=a.low
  have he:WeightedLayer.total (flipOuter g)=0 := by
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
    filter_upwards [a.pins.flat] with x hx hy
    rw [WeightedLayer.rise,(hx hy).2,q,sub_self,Pi.zero_apply]
  have s:=a.pins.state
  have hpos:0<t g-(r:ℝ):=sub_pos.mpr s.right
  exact WeightedLayer.ordered_reach s.meas s.alt s.sign s.pos s.left hc
    (by rw [he,zero_div,sub_zero];exact hpos) hπ hρ
    (sub_lt_sub_right (show t g<q g from a.pins.order) (r:ℝ)) (by
      rw [he,zero_div,sub_zero]
      exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_right (sub_lt_self _ (show (0:ℝ)<r from s.pos))
        hpos) hπ) ht

lemma peak :
    ∀ᵐ v:Pair,v.1<lowerCut g → lowerCut g<v.2 → D g v.1 v.2≤1-q g := by
  filter_upwards [ae_after (show ∀ᵐ v:T,_ from a.pins.state.sign)] with v hv hx hy
  rw [q,←ResetData.length]
  apply len_ae
  filter_upwards [hv] with z hz ht
  by_contra hu
  have hh : z≤lowerCut g:=le_of_not_gt hu
  have hi := peak_cost a.pins.state.alt (hx.trans hy).le (hh.trans hy.le) ht
  have hc : incident g (v.1,v.2,z) ≤ 1-(r:ℝ):=hz.mp ht
  linarith only [a.mid,hc,hi,show (v.1:ℝ)<q g from hx,show (z:ℝ)≤q g from hh]

lemma hit (hA:0<WeightedLayer.total g) {P:Pair→Prop} (hP:∀ᵐ v,P v) :
    ∃ v:Pair,P v ∧ v.1∈Strip.band g ∧ lowerCut g<v.2 ∧
      coreF g r<D g v.1 v.2 ∧ D g v.1 v.2≤1-q g := by
  by_contra hn
  apply hA.ne'
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Iio]
  filter_upwards [ae_fwd (hP.and (a.reach.and a.peak)),volume.ae_ne (0:I),
    volume.ae_ne (lowerCut (flipOuter g)),a.pins.flat] with x hx h₀ ht hf hq
  apply sub_eq_zero.mpr
  apply congrArg (fun z:I=>(z:ℝ))
  have hl:=lowerCut_le_upperTrace g (lt_of_le_of_ne x.2.1 h₀.symm)
  rcases hl.eq_or_lt with he|he
  · exact he.symm
  have hh : lowerCut (flipOuter g)<x := lt_of_le_of_ne
    (le_of_not_gt (fun h=>he.ne (hf h).1.symm)) ht.symm
  obtain ⟨y,hy,hu,hp,hr,hc⟩:=choose_rank he hx
  have hv : 0<D g x y := lt_of_le_of_ne (outDeg g (x,y)).2.1
    (fun e=>hu.not_ge (le_of_outDeg_zero a.pins.state.alt e.symm))
  exact (hn ⟨(x,y),hp,⟨hh,hq⟩,hy,hr hq hy hv,hc hq hy⟩).elim

end Source
#print axioms Source.hit
end Colouring.Continuum.Residual.Arms.Step
