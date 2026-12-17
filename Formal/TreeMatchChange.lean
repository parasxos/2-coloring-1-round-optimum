module

public import TreeMatchTally

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

namespace Partition

/-! K07. Two adjacent strips, compared to a single strip. Splitting
at i shifts both quantities by a common product of the two widths. -/

def offset (g:Rule) (d w:I) := coreD g-((w:ℝ)-d)
def advantage (g:Rule) (r d w:I) := coreK g r*offset g d w-WeightedLayer.total g
def prodGap (d i w:I) := ((i:ℝ)-d)*((w:ℝ)-i)
structure Outcome (g h:Rule) (r d w:I) (m:ℝ) : Prop where
  score : accrued g h r w - accrued g h r d = gain g r d w - m*advantage g r d w
  mass : M (piece g h w)-M (piece g h d) = massGain g d w - m*offset g d w

theorem single (hc:Calc g h r d w) : Outcome g h r d w 0 := by
  constructor
  · rw [hc.score,zero_mul,sub_zero]
  rw [hc.mass,zero_mul,sub_zero]

theorem double (hc:Calc g h r d i) (hd:Calc g h r i w) :
    Outcome g h r d w (prodGap d i w) := by
  constructor
  · rw [←sub_add_sub_cancel _ (accrued g h r i) _,hd.score,hc.score]
    unfold gain bonus prodGap advantage offset
    ring
  rw [←sub_add_sub_cancel _ (M (piece g h i)) _,hd.mass,hc.mass]
  unfold massGain prodGap offset coreD
  ring

lemma compare_outcome {x y:ℝ} (a:Source g r) (c:Bare g h r l p) (u:Cut p l w)
    (o:Stable g r) (ha:0<WeightedLayer.total g)
    (hh:Outcome g h r d w x) (hk:Measurable k) (hc:changesWithin g h k w)
    (he:piece g k d=piece g h d) (ht:Outcome g k r d w y) (hne:x≠y) :
    x*advantage g r d w < y*advantage g r d w := by
  obtain ⟨hl,hm⟩:=c.compare a u o hk hc
  have he' : accrued g k r d=accrued g h r d:=by rw [accrued_eq hk,accrued_eq c.meas,he]
  have h₀:=ht.score
  rw [he'] at h₀
  refine lt_of_le_of_ne (by linarith only [h₀,hh.score,hl]) ?_
  intro hz
  have hp:=hm (by linarith only [h₀,hh.score,hz])
  have hs:=ht.mass
  rw [hp,he] at hs
  have hu : offset g d w=0 :=
    (mul_eq_zero.mp (show (x-y)*offset g d w=0 by linarith only [hs,hh.mass])).resolve_left
      (sub_ne_zero.mpr hne)
  have hv : advantage g r d w=0 :=
    (mul_eq_zero.mp (show (x-y)*advantage g r d w=0 by rw [sub_mul,hz,sub_self])).resolve_left
      (sub_ne_zero.mpr hne)
  rw [advantage,hu,mul_zero] at hv
  linarith only [ha,hv]

lemma larger_split (a:Source g r) (c:Bare g h r l p) (u:Cut p l w)
    (o:Stable g r) (ha:0<WeightedLayer.total g)
    (hd:σ l ≤ d) (hi:d < i) (hj:i < w)
    {x:ℝ} (hh:Outcome g h r d w x) (he:x<prodGap d i w) :
    0<advantage g r d w := by
  obtain ⟨k,hk,hc,hm,h₁,h₂⟩:=split_trial a c hd hi hj
  exact pos_of_mul_pos_right ((sub_mul _ _ _).trans_gt
    (sub_pos.mpr (compare_outcome a c u o ha hh hk hc hm (double h₁ h₂) he.ne))) (sub_nonneg.mpr he.le)

lemma smaller_merge (a:Source g r) (c:Bare g h r l p) (u:Cut p l w)
    (o:Stable g r) (ha:0<WeightedLayer.total g)
    (hd:σ l ≤ d) (hw:d<w) {x:ℝ} (hh:Outcome g h r d w x) (he:0<x) :
    advantage g r d w < 0 := by
  obtain ⟨k,hk,hc,hm,h₁⟩:=merge_trial a c hd hw
  have ht:=compare_outcome a c u o ha hh hk hc hm (single h₁) he.ne'
  rw [zero_mul] at ht
  exact neg_of_mul_neg_right ht he.le

#print axioms compare_outcome
end Partition
end Colouring.Continuum.Residual.Arms.Step
