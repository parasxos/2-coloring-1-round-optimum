module

public import StrictWeightedAction

@[expose] public section


/-! W07. Deleting exteriors preserves the collision count on retained pairs. -/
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

variable (d:Regime g h l)
lemma restrict_prior (hh:Measurable h) (g:Rule) (l:I) (v:Pair) :
    paidPrior h (smaller g l) v=missingIn g h l v-cutIn g h l v := by
  unfold paidPrior smaller
  erw [setIntegral_sdiff (H_meas ..)
    ((paid_bd hh).comp (measurable_id.prodMk measurable_const)).int.integrableOn (H_J ..)]
  rfl
lemma restrict_after (hh:Measurable h) (g:Rule) (l:I) (v:Pair) :
    paidAfter h (smaller g l) v=missingOut g h l v-cutOut g h l v := by
  unfold paidAfter smaller
  erw [setIntegral_sdiff (H_meas ..)
    ((paid_bd hh).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).int.integrableOn (H_J ..)]
  rfl

include a b c d
lemma intact :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
      paidPrior h (smaller g l) v * paidAfter h (smaller g l) v =
      missingIn g h l v * missingOut g h l v := by
  filter_upwards [cut_in a b c d,cut_out a b c d,in_region a b c d,out_region a b c d]
    with v hv hw hi ho hx hy
  obtain ⟨hl,ht⟩ := hv hx hy
  obtain ⟨hr,hs⟩ := hw hx hy
  have he : incomingTrace g l v=0 ∨ outgoingTrace g l v=0 := by
    by_cases h:inDeg g v≤l
    · right
      have hh : ¬outDeg g v≤l := by
        intro h'
        rcases le_total (β g l) (α g l) with hl|hl
        · exact (ho hx hy h').1 (H_sub hl (hi hx hy h).1)
        exact (hi hx hy h).2 (H_sub hl (ho hx hy h').2)
      exact indicator_of_notMem (show v∉{v|outDeg g v≤l} from hh) _
    left
    exact indicator_of_notMem (show v∉{v|inDeg g v≤l} from h) _
  rw [restrict_prior c.blocks.meas,restrict_after c.blocks.meas,hl,hr]
  rcases he with he|he
  · rcases hs with hs|hs <;> simp [hs,he]
  rcases ht with ht|ht <;> simp [ht,he]

theorem restricted_value :
    value h (smaller g l) (price g) =
      (∫ v in smaller g l ×ˢ smaller g l,cell g h l v) -
      (∫ v in smaller g l ×ˢ smaller g l,cutIn g h l v*price g) := by
  have hu := prior_bd c.blocks.meas (smaller_meas g l)
  have he := prior_bd c.blocks.meas (show MeasurableSet (initial g l) from H_meas ..)
  rw [value,collision,←in_out_split c.blocks.meas,mul_comm,←integral_mul_const,
    ←integral_sub (hu.int.mul_const _).integrableOn
      (joint_bd c.blocks.meas (smaller_meas g l)).int.integrableOn,
    ←integral_sub (cell_bd c.blocks.meas g l).int.integrableOn
      (he.int.mul_const _).integrableOn]
  refine setIntegral_congr_ae ((smaller_meas g l).prod (smaller_meas g l)) ?_
  filter_upwards [intact a b c d] with v hv h
  rw [hv h.1.1 h.2.1,restrict_prior c.blocks.meas,cell]
  ring

#print axioms restricted_value


end Colouring.Continuum.Residual.Arms
