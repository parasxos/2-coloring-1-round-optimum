module

public import TreeMatchChange

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

namespace Partition

/-! K07. A midpoint split and a full merge suffice to force equality
of adjacent widths. The tie case would change the mean. -/

lemma two_equal (a:Source g r) (c:Bare g h r l p) (u:Cut p l w)
    (o:Stable g r) (ha:0<WeightedLayer.total g) (v:Slab p l d i) (v':Slab p l i w) :
    (i:ℝ)-d=(w:ℝ)-i := by
  have hh:=double (bare_tally a c u.inner v) (bare_tally a c u.inner v')
  have hw:=v.span.trans v'.span
  have hg:0<prodGap d i w:=mul_pos (sub_pos.mpr v.span) (sub_pos.mpr v'.span)
  have he:=smaller_merge a c u o ha v.low hw hh hg
  by_contra hn
  let m:I:=⟨((d:ℝ)+w)/2,by constructor <;>linarith only [d.2.1,d.2.2,w.2.1,w.2.2]⟩
  have hm:d < m := show (d:ℝ)<((d:ℝ)+w)/2 by linarith only [show (d:ℝ)<w from hw]
  have hm':m<w := show ((d:ℝ)+w)/2<(w:ℝ) by linarith only [show (d:ℝ)<w from hw]
  refine he.not_gt (larger_split a c u o ha v.low hm hm' hh ?_)
  unfold prodGap
  change _ < (((d:ℝ)+w)/2-d)*((w:ℝ)-((d:ℝ)+w)/2)
  linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]

end Partition
open Colouring.Continuum.Residual.Arms.Step.Partition
variable (a:Source g r) (c:Fresh g h r l p) (o:Stable g r)
  (ha:0<WeightedLayer.total g) (hp:0<plateauLength (flipOuter g))
include c hp
lemma final_cut :
    ∃ w:I, (w:ℝ)-(σ l:ℝ)=plateauLength (flipOuter g) ∧ Cut p l w ∧ Slab p l (σ l) w := by
  obtain ⟨w,hw,hu⟩:=c.blocks.last
  have he : (w:ℝ)-(σ l:ℝ)=plateauLength (flipOuter g):=by
    rw [unitInterval.coe_symm_eq,hw]
    ring
  have hh:σ l<w:=show (σ l:ℝ)<w from sub_pos.mp (he.trans_gt hp)
  exact ⟨w,he,fresh_cut c hh hu,le_rfl,hh,Eventually.of_forall fun _ h h'=>(h.not_gt h').elim,hu⟩

include a o ha
theorem strict_width :
    coreK g r*plateauLength (flipOuter g)<coreK g r*coreD g-WeightedLayer.total g := by
  obtain ⟨w,hw,hu,hv⟩:=final_cut c hp
  obtain ⟨i,hi,hj⟩:=exists_between hu.low
  have hh:=single (bare_tally a (fresh_bare c) hu.inner hv)
  have he:=larger_split a (fresh_bare c) hu o ha le_rfl hi hj hh
    (mul_pos (sub_pos.mpr hi) (sub_pos.mpr hj))
  rw [advantage,offset,hw] at he
  linarith only [he]

theorem width_next {β:I} {k:Rule} (hl:l<β) (d:Bare g k r β (p.push l β)) :
    (β:ℝ)-l=plateauLength (flipOuter g) := by
  obtain ⟨w,hw,hu,hv⟩:=final_cut c hp
  have he : σ β<σ l:=unitInterval.symm_lt_symm.mpr hl
  have hx:Slab (p.push l β) β (σ β) (σ l):=by
    refine ⟨le_rfl,he,Eventually.of_forall fun _ h h'=>(h.not_gt h').elim,?_⟩
    filter_upwards with i _ hi
    exact ⟨ite_eq_right hi.not_gt,ite_eq_right hi.not_gt⟩
  have hy:Slab (p.push l β) β (σ l) w:=by
    refine ⟨he.le,hv.span,hx.next,?_⟩
    filter_upwards [hv.on] with i hi h₁ h₂
    simpa only [Blocks.push,ite_eq_left h₁] using hi h₁ h₂
  have hh:=two_equal a d (hu.push hl) o ha hx hy
  rw [hw,unitInterval.coe_symm_eq,unitInterval.coe_symm_eq] at hh
  linarith only [hh]

#print axioms strict_width
#print axioms width_next
end Colouring.Continuum.Residual.Arms.Step
