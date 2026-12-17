module

public import TreeEulerLowPin
public import TreeEulerLowScalar

@[expose] public section


/-! R10. Upper estimate on low columns of the original representative.
The cube cost is charged pointwise to the omissions of its band section. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

def armRate (g : Rule) (l : I) := Large.gap g*
  max 0 (β g l-2*(height g l+Large.gap g)+tariff g l)/(α g l-height g l)

include a c
lemma low_joint (hα : height g l+Large.gap g ≤ α g l) :
    ∀ᵐ v : Pair, v.1∈arm g l → v.2∈Strip.band g →
      column g h l v ≤ 2*(height g l+Large.gap g)*outX g h v +
        β g l*max (height g l+Large.gap g-nA g l v.1-2*outX g h v) 0 := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_rev (low_cells a c hα))] with v hv hy _
  let r := height g l+Large.gap g
  let d := outX g h v
  let t := max (r-nA g l v.1-2*d) 0
  have hd : 0 ≤ d := (outX_bounds g c.blocks.meas a.term.sel v).1
  have hu : Bounded (fun i => W h i v.1 v.2) :=
    (Collapse.bbits c.blocks.meas).comp (measurable_id.prodMk measurable_const)
  have hn : Bounded (fun i => incoming g h l (i,v.1)) :=
    (incoming_bd g l c.blocks.meas).comp (measurable_id.prodMk measurable_const)
  have he : (∫ i in Strip.J g l, (r-incoming g h l (i,v.1))*W h i v.1 v.2-
      2*d*W h i v.1 v.2) ≤ ∫ i in Strip.J g l, (arm g l).indicator (fun _ => t) i := by
    refine setIntegral_mono_on_ae ((((Bounded.const r).sub hn).mul hu).int.sub
      (hu.int.const_mul _)).integrableOn ((integrable_const _).indicator
        (Arms.H_meas _ _ _)).integrableOn measurableSet_Ioo ?_
    filter_upwards [hv] with i hi hi'
    have hw : W h i v.1 v.2 ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    have ht := hi hi' hy
    by_cases hm₀ : i∈arm g l
    · rw [indicator_of_mem hm₀]
      have hp : r-incoming g h l (i,v.1)-2*d ≤ t :=
        le_trans (by linarith only [ht.1] : _ ≤ r-nA g l v.1-2*d) (le_max_left _ _)
      linarith only [mul_le_mul hp hw.2 hw.1 (show 0 ≤ t from le_max_right _ _)]
    rw [indicator_of_notMem hm₀]
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right
      ((sub_nonpos.mpr (ht.2 hm₀)).trans (by positivity)) hw.1)
  have hm := Arms.H_meas g l (β g l)
  erw [integral_sub (((Bounded.const r).sub hn).mul hu).int.integrableOn
    (hu.int.const_mul _).integrableOn,integral_const_mul,
    integral_indicator hm,setIntegral_const,smul_eq_mul,measureReal_def,
    Measure.restrict_apply hm,inter_eq_self_of_subset_left (Arms.H_J _ _ _),
    ← measureReal_def,arm_mass a c] at he
  change _ - 2*d*incoming g h l v ≤ β g l*t at he
  unfold column
  dsimp only [d,t,r] at he
  linarith only [he]

include b
theorem low_column (hα : height g l+Large.gap g ≤ α g l) (hd : 2*Large.gap g ≤ β g l) :
    ∀ᵐ v : Pair, v.1∈arm g l → v.2∈Strip.band g →
      column g h l v + tariff g l*omitB g h v ≤
        2*Large.gap g*(height g l+Large.gap g)+armRate g l*(α g l-nA g l v.1) := by
  filter_upwards [low_joint a c hα,measurePreserving_fst.quasiMeasurePreserving.ae
    (Arms.left_arm a b c)] with v hv ht hy hz
  have hp := lt_trans (show 0 < bCut f from a.active.bpos) c.width
  exact (add_le_add_left (hv hy hz) _).trans
    (low_scalar hp c.pos (ht hy).1.le (nA_le a hy.1) hα
      (outX_bounds g c.blocks.meas a.term.sel v) hd)

#print axioms low_column
end Colouring.Continuum.Residual.Mark
