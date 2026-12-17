module

public import StrictWeightedScore

@[expose] public section


/-! W07. Distribute all position marks before using the vanishing exterior terms. -/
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

open Hessian (W)
def anchorPart (g h: Rule) (l:I) (v:T) :=
  (1-W h v.1 v.2.1 v.2.2)*(price g-missingOut g h l v.2)-
    (1-W h v.2.1 v.2.2 v.1)*missingIn g h l v.2
def nextPart (g h:Rule) (l:I) (v:T) :=
  (1-W h v.2.1 v.1 v.2.2)*(price g-missingOut g h l (v.1,v.2.2))
def prevPart (g h:Rule) (l:I) (v:T) :=
  (1-W h v.2.1 v.1 v.2.2)*missingIn g h l (v.2.1,v.1)
def lastPart (g h:Rule) (l:I) (v:T) := (1-W h v.2.1 v.2.2 v.1)*price g
def cell (g h:Rule) (l:I) (v:Pair) :=
  missingIn g h l v*price g - missingIn g h l v*missingOut g h l v

variable (hh:Measurable h)
include hh
lemma cell_bd (g:Rule) (l:I) : Bounded (cell g h l) :=
  ((miss_prior_bd hh g l).mul (Bounded.const _)).sub
    ((miss_prior_bd hh g l).mul (miss_after_bd hh g l))
lemma anchor_bd (g:Rule) (l:I) : Bounded (anchorPart g h l) :=
  ((paid_bd hh).mul ((Bounded.const _).sub ((miss_after_bd hh g l).comp measurable_snd))).sub
    (((paid_bd hh).comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))).mul
      ((miss_prior_bd hh g l).comp measurable_snd))
lemma next_bd (g:Rule) (l:I) : Bounded (nextPart g h l) :=
  ((paid_bd hh).comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).mul
    ((Bounded.const _).sub ((miss_after_bd hh g l).comp
      (measurable_fst.prodMk measurable_snd.snd)))
lemma prev_bd (g:Rule) (l:I) : Bounded (prevPart g h l) :=
  ((paid_bd hh).comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))).mul
    ((miss_prior_bd hh g l).comp (measurable_snd.fst.prodMk measurable_fst))
lemma last_bd' (g:Rule) (l:I) : Bounded (lastPart g h l) :=
  ((paid_bd hh).comp (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_fst))).mul
    (Bounded.const _)
lemma action_parts (g:Rule) (l:I) :
    (∫ x in initial g l,action g h l x) =
      (∫ v in initial g l ×ˢ J g l ×ˢ J g l,anchorPart g h l v) +
      (∫ v in initial g l ×ˢ J g l ×ˢ J g l,nextPart g h l v) -
      (∫ v in initial g l ×ˢ J g l ×ˢ J g l,prevPart g h l v) +
      (∫ v in initial g l ×ˢ J g l ×ˢ J g l,lastPart g h l v) := by
  have ha := anchor_bd hh g l
  have hn := next_bd hh g l
  have hp := prev_bd hh g l
  have hl := last_bd' hh g l
  erw [←integral_add ha.int.integrableOn hn.int.integrableOn,
    ←integral_sub (ha.add hn).int.integrableOn hp.int.integrableOn,
    ←integral_add ((ha.add hn).sub hp).int.integrableOn hl.int.integrableOn,
    Measure.volume_eq_prod (α:=I) (β:=Pair),setIntegral_prod _
      (((ha.add hn).sub hp).add hl).int.integrableOn]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with v
  simp only [anchorPart,nextPart,prevPart,lastPart]
  ring

lemma cell_total (g:Rule) (l:I) :
    (∫ v in J g l ×ˢ J g l,cell g h l v)=unweighted g h l := by
  unfold cell
  rw [integral_sub ((miss_prior_bd hh g l).int.mul_const _).integrableOn
    ((miss_prior_bd hh g l).mul (miss_after_bd hh g l)).int.integrableOn,
    integral_mul_const,raw_in hh,mul_comm]
  rfl

#print axioms action_parts


end Colouring.Continuum.Residual.Arms
