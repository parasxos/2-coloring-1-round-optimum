module

public import StrictAnchorKernel

@[expose] public section


/-! W00. The two nominal costs and both exact surplus terms are integrable. -/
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

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

lemma positive_bd {F:Pair→ℝ} (hb:Bounded F) : Bounded (fun v => max (F v) 0) := by
  obtain ⟨C,hC⟩ := hb.bound
  refine ⟨hb.meas.max measurable_const,C,fun v => ?_⟩
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le ((le_abs_self _).trans (hC v)) ((abs_nonneg _).trans (hC v))

lemma average_bd {F:Pair→ℝ} (hb:Bounded F) {S:Set I} (hs:MeasurableSet S) :
    Bounded (fun x => ∫ y in S,F (x,y)) := by
  convert (hb.indicator (hs.preimage measurable_snd)).row using 1
  funext x
  rw [←integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h:y∈S
  · rw [indicator_of_mem h,indicator_of_mem (show (x,y)∈Prod.snd ⁻¹' S from h)]
  rw [indicator_of_notMem h,indicator_of_notMem (show (x,y)∉Prod.snd ⁻¹' S from h)]

lemma extra_bd (hg:Measurable g) (l:I) : Bounded (extra g l) := by
  have ht := positive_bd ((((right_bd hg l).comp measurable_fst).add
    ((left_bd hg l).comp measurable_snd)).sub (Bounded.const (K₀ g l)))
  exact (average_bd ht (H_meas ..)).add (average_bd (ht.comp measurable_swap) (H_meas ..))

lemma toll_bd (hg:Measurable g) (l:I) : Bounded (fun v:Pair=>toll g l v.1 v.2) := by
  have ht := ((right_bd hg l).comp (measurable_fst (β:=I))).mul ((left_bd hg l).comp measurable_snd)
  exact ht.add (ht.comp measurable_swap)

lemma toll_bill {ρ:I→ℝ} (hg:Measurable g) (l:I) (hr:Bounded ρ) :
    (∫ v:Pair,ρ v.1*ρ v.2*toll g l v.1 v.2) =
      2*Hessian.avg ρ (rightCost g l)*Hessian.avg ρ (leftCost g l) := by
  have hr' := (hr.mul (right_bd hg l)).int
  have hl' := (hr.mul (left_bd hg l)).int
  have he (v:Pair) : ρ v.1*ρ v.2*toll g l v.1 v.2=
      (ρ v.1*rightCost g l v.1)*(ρ v.2*leftCost g l v.2)+
      (ρ v.1*leftCost g l v.1)*(ρ v.2*rightCost g l v.2) := by unfold toll;ring
  simp_rw [he]
  erw [Measure.volume_eq_prod,integral_add (hr'.mul_prod hl') (hl'.mul_prod hr'),
    integral_prod_mul (fun x=>ρ x*rightCost g l x) (fun y=>ρ y*leftCost g l y),
    integral_prod_mul (fun x=>ρ x*leftCost g l x) (fun y=>ρ y*rightCost g l y)]
  unfold Hessian.avg
  ring

#print axioms toll_bill
#print axioms extra_bd


end Colouring.Continuum.Residual.Arms
