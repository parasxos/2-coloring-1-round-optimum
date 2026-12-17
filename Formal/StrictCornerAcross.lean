module

public import StrictCornerStrip

@[expose] public section


/-! W09. Removing the last strip anchor from separated slots cancels all remaining one-rank charges. -/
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

variable (hw:σ l<w) (hu:∀ᵐ i,σ l < i → i<w → p.lo i=σ l ∧ p.hi i=w)

include a b c hw hu
theorem last_side :
    ∀ᵐ v:Pair,v.1∈J g l → v.2∈E₁ l w →
      Hessian.Z h v.1 v.2 = ∫ z in Iio w,zval h v.1 v.2 z := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [center_fiber (shell_pins a b c hw hu)] with v hv hx hi
  refine z_of c.blocks.meas measurableSet_Iio ?_
  filter_upwards [hv,Swap.geometry a c hw hu,zone g l] with z hz hg hh
  have ht := hq.trans hi.1
  rcases hh with hh|hh|hh|hh
  · have hl := hh.trans_le a.term.sel.orient
    exact iff_of_true (hz.high hl ht) (hl.trans (hq.trans hw))
  · exact iff_of_true (hz.high hh.2 ht) (hh.2.trans (hq.trans hw))
  · exact iff_of_true (hz.late hx.1 hh hi.1) (hh.2.trans hw)
  have he := hz.P hx.1 hh ht
  rcases lt_or_gt_of_ne hg.neq with hr|hr
  · exact iff_of_true (by_contra (fun h => hi.1.not_gt ((he.mp h).2.trans_eq
      (hg.base ⟨hh,hr⟩).1))) hr
  exact iff_of_false (he.mpr ⟨(hx.2.trans hh).trans (hg.above hr).2,hi.2.trans_le (hg.above hr).1⟩)
    hr.not_gt

theorem side_last :
    ∀ᵐ v:Pair,v.1∈E₁ l w → v.2∈J g l →
      Hessian.Z h v.1 v.2 = zmark h l v.1 v.2 := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [center_fiber (shell_pins a b c hw hu)] with v hv hi hy
  refine z_of c.blocks.meas measurableSet_Iio ?_
  filter_upwards [hv,Swap.geometry a c hw hu,zone g l] with z hz hg hh
  rcases hh with hh|hh|hh|hh
  · have hl := hh.trans_le a.term.sel.orient
    exact iff_of_true (hz.high hl hy.1) (hl.trans hq)
  · exact iff_of_true (hz.high hh.2 hy.1) (hh.2.trans hq)
  · exact iff_of_true (hz.early hi.1 hh (a.term.sel.orient.trans_lt hy.1)) hh.2
  have he := hz.P (hq.trans hi.1) hh hy.1
  rcases lt_or_gt_of_ne hg.neq with hr|hr
  · exact iff_of_false (he.mpr ⟨hi.2.trans_eq (hg.base ⟨hh,hr⟩).2.symm,
      hy.2.trans_eq (hg.base ⟨hh,hr⟩).1.symm⟩) hh.not_gt
  exact iff_of_false (he.mpr ⟨(hi.2.trans hr).trans (hg.above hr).2,
    (hy.2.trans hw).trans_le (hg.above hr).1⟩) hh.not_gt

theorem middle_last :
    ∀ᵐ i:I,i∈E₁ l w → ∃ C:ℝ,∀ᵐ v:Pair,v.1∈cradle g l → v.2∈cradle g l →
      zmark h l v.1 v.2-Hessian.Z h v.1 i-Hessian.Z h i v.2=C := by
  filter_upwards [ae_rev (last_side a b c hw hu),ae_fwd (side_last a b c hw hu)]
    with i hi hi' he
  let S := Iio w \ Iio (σ l)
  have hs : MeasurableSet S := measurableSet_Iio.diff measurableSet_Iio
  let F := fun z:I => 1-(1-q g)-D h z i
  refine ⟨-zmark h l i i-(∫ z in S,F z),?_⟩
  have hh := c.blocks.meas
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hi,
    measurePreserving_snd.quasiMeasurePreserving.ae hi',
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_fwd (Swap.strip_degrees a b c hw hu))]
    with v hv hw' hn hx hy
  have hm : (∫ z in S,zval h v.1 i z)=(∫ z in S,F z) := by
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hn,volume.ae_ne (σ l)] with z hz he' h'
    exact congrArg (fun u:ℝ=>1-u-D h z i) (hz (.inl hx.1.1) ⟨lt_of_le_of_ne (le_of_not_gt h'.2)
      he'.symm,h'.1⟩)
  dsimp only [S] at hm
  rw [setIntegral_sdiff measurableSet_Iio (zint hh _ _).integrableOn (Iio_subset_Iio hw.le)] at hm
  rw [hv hx.1.1 he,hw' he hy.1.1]
  have hz : zmark h l v.1 v.2-zmark h l v.1 i=zmark h l i v.2-zmark h l i i := by
    unfold zmark
    rw [←integral_sub (zint hh _ _).integrableOn (zint hh _ _).integrableOn,
      ←integral_sub (zint hh _ _).integrableOn (zint hh _ _).integrableOn]
    apply integral_congr_ae
    filter_upwards with z
    unfold zval
    ring
  unfold zmark at *
  linarith only [hm,hz]

#print axioms middle_last


end Colouring.Continuum.Residual.Arms
