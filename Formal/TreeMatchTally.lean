module

public import TreeMatchPaint

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

namespace Partition

/-! K07. Score and mean increments, each charged at the first
strip hit. -/

def bonus (K D A x:ℝ) := x^2*((K*D-A)/2-K*x/3)
def gain (g:Rule) (r i j:I) :=
  prim g r j - prim g r i + bonus (coreK g r) (coreD g) (WeightedLayer.total g) ((j:ℝ)-i)
def massGain (g:Rule) (i j:I) :=
  ((j:ℝ)-i)*(((j:ℝ)-t g)*((i:ℝ)-t g)+(coreD g*((j:ℝ)-q g)-WeightedLayer.total g))

structure Calc (g h:Rule) (r i j:I) : Prop where
  score : accrued g h r j - accrued g h r i = gain g r i j
  mass : M (piece g h j)-M (piece g h i) = massGain g i j

lemma tally (a:Source g r) (hh:Measurable h) (hm:Copies g h) (hd:cEdge g r≤d) (hw:d<w)
    (hF:Form g h d w) : Calc g h r d w := by
  have he:=a.pins.order.le.trans (a.qedge.le.trans hd)
  have hv:=hd.trans hw.le
  have hx:=difference a hm hd hw hF
  exact ⟨slab_score_cross a hh he hw.le hv (access a hm) hx,single_mass_cross a hh he hw.le hv hx⟩

lemma bare_tally (a:Source g r) (c:Bare g h r l p) (hI:Interior p l) (v:Slab p l d w) :
    Calc g h r d w :=
  tally a c.meas (copies c) ((c.span a).trans v.low) v.span (actual a c hI v)

lemma painted (a:Source g r) (hh:Measurable h) (hm:Copies g h) (hb:Band g h d)
    (hd:cEdge g r≤d) (hw:d<w) : Calc g (paint g h d w) r d w :=
  tally a (paint_meas hh _ _ _) (unchanged_low hm _ _) hd hw (realized a hd hb hm _)

lemma merge_trial (a:Source g r) (c:Bare g h r l p) (hd:σ l ≤ d) (hw:d<w) :
    ∃ k:Rule, Measurable k ∧ changesWithin g h k w ∧ piece g k d=piece g h d ∧ Calc g k r d w :=
  ⟨_,paint_meas c.meas _ _ _,support a.pins.order.le d w h,same_inside le_rfl _ _ _,
    painted a c.meas (copies c) (cross_up c hd) ((c.span a).trans hd) hw⟩

lemma split_trial (a:Source g r) (c:Bare g h r l p) (hd:σ l ≤ d) (hi:d < i) (hw:i < w) :
    ∃ k:Rule, Measurable k ∧ changesWithin g h k w ∧ piece g k d=piece g h d ∧
      Calc g k r d i ∧ Calc g k r i w := by
  let k₁:=paint g h d i
  have hu:=paint_meas c.meas g d i
  have hk:=paint_meas hu g i w
  have hx:=support a.pins.order.le d i h
  have hy:=support a.pins.order.le i w k₁
  refine ⟨_,hk,?_,(same_inside hi.le g k₁ w).trans (same_inside le_rfl g h i),?_,
    painted a hu (unchanged_low (copies c) d i) (cross_paint (cross_up c hd) hi.le i)
      (((c.span a).trans hd).trans hi.le) hw⟩
  · filter_upwards [hx,hy] with v h₁ h₂ hv
    by_cases hz:paint g k₁ i w v=k₁ v
    · obtain ⟨h₁,h₂,h₃,h₄⟩:=h₁ (fun h=>hv (hz.trans h))
      exact ⟨⟨h₁.1,h₁.2.trans hw⟩,⟨h₂.1,h₂.2.trans hw⟩,⟨h₃.1,h₃.2.trans hw⟩,h₄⟩
    exact h₂ hz
  have hc:=painted a c.meas (copies c) (cross_up c hd) ((c.span a).trans hd) hi
  constructor
  · rw [accrued_eq hk,accrued_eq hk,same_inside le_rfl,same_inside hi.le,
      ←accrued_eq hu,←accrued_eq hu]
    exact hc.score
  rw [same_inside le_rfl,same_inside hi.le]
  exact hc.mass

#print axioms split_trial
end Partition
end Colouring.Continuum.Residual.Arms.Step
