module

public import StrictAnchorOutcome
public import SharpChildAxisFinal

@[expose] public section


/-! W00. No null top and no reversed ordering after the joint quadratic test. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def JointTest (g:Rule) (l:I) (Q T C:ℝ) : Prop :=
  0≤C ∧ MixedBound g l Q T C

def positive_test (f g:Rule) (l:I) (δ:ℝ) : Prop :=
  JointTest g l (β g l-δ) (α g l+δ) (pen f g l (β g l-δ-A₀ g l/K₀ g l))
def negative_test (f g:Rule) (l:I) (δ:ℝ) : Prop :=
  JointTest g l (β g l+δ) (α g l-δ) (pen f g l (α g l-δ-B₀ g l/K₀ g l))

include a b c
theorem null_excluded (hn:volume (Action.hiC (residual g l))=0)
    (ht:positive_test f g l 0) : False := by
  obtain ⟨he,hq,_⟩ := Swap.null_case a b c hn
  have hp := forward_cap a b c (le_refl 0) (by linarith only [he])
  have hd := mixed_outcome a b c hp ht.1 ht.2
  obtain ⟨ha,hb⟩ := left_sliver a b c hd hq.le
  linarith only [ha,hb,he,mul_pos c.pos (sub_pos.mpr hq)]

theorem positive_flat {δ:ℝ} (hd:0<δ) (ht:0≤K₀ g l*(β g l-α g l-δ)-A₀ g l+B₀ g l)
    (hv:positive_test f g l δ) :
    α g l<β g l ∧ B₀ g l=0 ∧ FlatJoint g l := by
  have hh := mixed_outcome a b c (forward_cap a b c hd.le ht) hv.1 hv.2
  have hq : α g l<β g l := by
    by_contra! h
    obtain ⟨ha,hb⟩ := left_sliver a b c hh h
    linarith only [ht,ha,hb,mul_nonneg c.pos.le (sub_nonneg.mpr h),mul_pos (K_pos a c) hd]
  exact ⟨hq,(right_sliver a b c hh hq.le).1,hh⟩

theorem negative_flat {δ:ℝ} (hd:0<δ) (ht:0≤K₀ g l*(α g l-β g l-δ)-B₀ g l+A₀ g l)
    (hv:negative_test f g l δ) :
    β g l<α g l ∧ A₀ g l=0 ∧ FlatJoint g l := by
  have hh := mixed_outcome a b c (reverse_cap a b c hd.le ht) hv.1 hv.2
  have hq : β g l<α g l := by
    by_contra! h
    obtain ⟨ha,hb⟩ := right_sliver a b c hh h
    linarith only [ht,ha,hb,mul_nonneg c.pos.le (sub_nonneg.mpr h),mul_pos (K_pos a c) hd]
  exact ⟨hq,(left_sliver a b c hh hq.le).1,hh⟩

#print axioms null_excluded
#print axioms positive_flat
#print axioms negative_flat


end Colouring.Continuum.Residual.Arms
