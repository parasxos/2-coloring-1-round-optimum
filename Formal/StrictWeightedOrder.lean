module

public import StrictWeightedMarked

@[expose] public section


/-! W07. Reorder each paid position so the central pair gives its full collision cost. -/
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

variable {S S₁ S₂:Set I} {V:T→ℝ} {Y:Pair→ℝ}
lemma triple_mid (hv:Bounded V) (hs:MeasurableSet S₁) :
    (∫ v in S ×ˢ S₁ ×ˢ S₂,V v) = ∫ p in S ×ˢ S₂,∫ x in S₁,V (p.1,x,p.2) := by
  let V' := fun p:T => V (p.1,p.2.2,p.2.1)
  have he : Bounded V' := hv.comp (measurable_fst.prodMk
    (measurable_snd.snd.prodMk measurable_snd.fst))
  trans ∫ v in S ×ˢ S₂ ×ˢ S₁,V' v
  · erw [Measure.volume_eq_prod (α:=I) (β:=Pair),setIntegral_prod _ hv.int.integrableOn,
      setIntegral_prod _ he.int.integrableOn]
    apply integral_congr_ae
    filter_upwards with x
    have hu := hv.comp (show Measurable (fun p:Pair => (x,p)) from
      measurable_const.prodMk measurable_id)
    have hw := he.comp (show Measurable (fun p:Pair => (x,p)) from
      measurable_const.prodMk measurable_id)
    erw [Measure.volume_eq_prod (α:=I) (β:=I),←Measure.prod_restrict,
      integral_prod_symm _ (by rw [Measure.prod_restrict,←Measure.volume_eq_prod];exact hu.int.integrableOn),
      setIntegral_prod _ hw.int.integrableOn]
  exact triple_last he hs

lemma transposed (hy:Bounded Y) (S S₁:Set I) :
    (∫ v in S ×ˢ S₁,Y v.swap)=∫ v in S₁ ×ˢ S,Y v := by
  erw [Measure.volume_eq_prod (α:=I) (β:=I),setIntegral_prod _ (hy.comp measurable_swap).int.integrableOn,
    ←Measure.prod_restrict,integral_prod_symm _
      (by rw [Measure.prod_restrict,←Measure.volume_eq_prod];exact hy.int.integrableOn)]
  rfl

variable (hh:Measurable h)
include hh
lemma int_next (g:Rule) (l:I) :
    (∫ v in initial g l ×ˢ J g l ×ˢ J g l,nextPart g h l v) =
    ∫ v in initial g l ×ˢ J g l,cell g h l v := by
  rw [triple_mid (next_bd hh g l) measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with p
  unfold nextPart cell
  dsimp only
  erw [integral_mul_const]
  exact mul_sub _ _ _

lemma int_prev (g:Rule) (l:I) :
    (∫ v in initial g l ×ˢ J g l ×ˢ J g l,prevPart g h l v) =
    ∫ v in J g l ×ˢ initial g l,missingIn g h l v*missingOut g h l v := by
  rw [triple_last (prev_bd hh g l) measurableSet_Ioo,
    ←transposed ((miss_prior_bd hh g l).mul (miss_after_bd hh g l))]
  apply integral_congr_ae
  filter_upwards with p
  unfold prevPart
  dsimp only
  erw [integral_mul_const,mul_comm]
  rfl

lemma int_last (g:Rule) (l:I) :
    (∫ v in initial g l ×ˢ J g l ×ˢ J g l,lastPart g h l v) =
    ∫ v in J g l ×ˢ initial g l,missingIn g h l v*price g := by
  rw [triple_mid (last_bd' hh g l) measurableSet_Ioo,
    ←transposed ((miss_prior_bd hh g l).mul (Bounded.const _))]
  apply integral_congr_ae
  filter_upwards with p
  unfold lastPart
  erw [integral_mul_const]
  rfl

#print axioms int_next
#print axioms int_prev
#print axioms int_last


end Colouring.Continuum.Residual.Arms
