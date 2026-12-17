module

public import StrictWeightedOrder
public import StrictWeightedSections

@[expose] public section


/-! W07. Integrate positions against the removed interval. -/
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
include a b c d
lemma int_anchor :
    (∫ v in initial g l ×ˢ J g l ×ˢ J g l,anchorPart g h l v) =
    (∫ v in J g l ×ˢ J g l, cutIn g h l v * price g) := by
  rw [triple_first (anchor_bd c.blocks.meas g l)]
  refine setIntegral_congr_ae (measurableSet_Ioo.prod measurableSet_Ioo) ?_
  filter_upwards [cut_in a b c d,cut_out a b c d] with v hv hw hz
  obtain ⟨hl,ht⟩ := hv hz.1 hz.2
  obtain ⟨hr,hs⟩ := hw hz.1 hz.2
  unfold anchorPart
  dsimp only
  erw [integral_sub (((paid_bd c.blocks.meas).comp
      (measurable_id.prodMk measurable_const)).int.mul_const _).integrableOn
    (((paid_bd c.blocks.meas).comp (measurable_const.prodMk
      (measurable_const.prodMk measurable_id))).int.mul_const _).integrableOn,
    integral_mul_const,integral_mul_const]
  change cutIn g h l v*(price g-missingOut g h l v)-cutOut g h l v*missingIn g h l v=_
  rw [hl,hr]
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> simp [hs,ht]

theorem action_int :
    (∫ x in initial g l, action g h l x) =
    (∫ v in J g l ×ˢ J g l, cutIn g h l v * price g)
    + (∫ v in initial g l ×ˢ J g l, cell g h l v)
    + (∫ v in J g l ×ˢ initial g l, cell g h l v) := by
  rw [action_parts c.blocks.meas,int_anchor a b c d,int_next c.blocks.meas,
    int_prev c.blocks.meas,int_last c.blocks.meas]
  unfold cell
  rw [integral_sub ((miss_prior_bd c.blocks.meas g l).int.mul_const _).integrableOn
    ((miss_prior_bd c.blocks.meas g l).mul (miss_after_bd c.blocks.meas g l)).int.integrableOn,
    integral_sub ((miss_prior_bd c.blocks.meas g l).int.mul_const _).integrableOn
    ((miss_prior_bd c.blocks.meas g l).mul (miss_after_bd c.blocks.meas g l)).int.integrableOn]
  ring

#print axioms action_int


end Colouring.Continuum.Residual.Arms
