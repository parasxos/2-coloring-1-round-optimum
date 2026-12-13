import StrictEulerPins
import TreeEulerData

/-! R10. Incoming, outgoing and marked pair values near either edge of the band. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Hessian (W W_false W_true)
open ResetData (inc outSet length)
lemma inside {F:I→ℝ} {a:ℝ} (hs : Selected g)
    (he : ∀ᵐ z:I, z∈Strip.band g → F z=a) :
    (∫ z in Strip.band g,F z)=Large.gap g*a := by
  rw [setIntegral_congr_ae measurableSet_Ioo (g:=fun _ => a) he,setIntegral_const,
    smul_eq_mul,band_mass hs]

include a b c
theorem pins : Mark.Pins g h := by
  have ha := ae_before (Residual.Pins.outer a b c)
  have hc := ae_after (Residual.Pins.outer a b c)
  refine ⟨?_,?_,?_,?_,?_⟩
  · filter_upwards [ha,hc] with v hv hv' h₁ h₂
    have hu : v.1<lowerCut g := h₁.trans_le a.term.sel.orient
    refine ⟨?_,?_,?_,?_⟩
    · change volume.real (inc h v.1 v.2) = 1-(small g:ℝ)
      rw [← length]
      apply measureReal_congr
      filter_upwards [hv,volume.ae_ne (small g)] with z hz hn
      apply propext
      rcases lt_or_gt_of_ne hn with hl|hl
      · exact iff_of_false (fun h => h₂.not_gt ((hz.low hl hu).mp h)) hl.not_gt
      exact iff_of_true (hz.fill hl h₁) hl
    · change volume.real (outSet h v.1 v.2) = 1-(lowerCut g:ℝ)
      rw [← length]
      exact measureReal_congr (hv'.mono fun _ hz => propext (hz.low h₁ h₂))
    · rw [inX,inside (a:=1) a.term.sel,mul_one]
      filter_upwards [hv] with z hz hz'
      exact W_true (hz.fill hz'.1 h₁)
    rw [outX,inside (a:=0) a.term.sel,mul_zero]
    filter_upwards [hv'] with z hz hz'
    exact W_false fun h => hz'.2.not_gt ((hz.low h₁ h₂).mp h)
  · filter_upwards [ha,hc] with v hv hv' h₁ h₂
    refine ⟨?_,?_,?_,?_⟩
    · change volume.real (inc h v.1 v.2) = 1
      rw [← probReal_univ (μ:=volume (α:=I))]
      exact measureReal_congr (hv.mono fun _ hz => propext (iff_of_true (hz.high h₁ h₂) trivial))
    · change volume.real (outSet h v.1 v.2) = 0
      rw [← measureReal_empty (μ:=volume (α:=I))]
      exact measureReal_congr (hv'.mono fun _ hz => propext (iff_of_false (hz.stop h₁ h₂) id))
    · rw [inX,inside (a:=1) a.term.sel,mul_one]
      filter_upwards [hv] with z hz _
      exact W_true (hz.high h₁ h₂)
    rw [outX,inside (a:=0) a.term.sel,mul_zero]
    filter_upwards [hv'] with z hz _
    exact W_false (hz.stop h₁ h₂)
  · filter_upwards [ha] with v hv h₁ h₂
    constructor
    · change volume.real (inc h v.1 v.2) = 0
      rw [← measureReal_empty (μ:=volume (α:=I))]
      exact measureReal_congr (hv.mono fun _ hz => propext (iff_of_false (hz.last h₁ h₂) id))
    rw [inX,inside (a:=0) a.term.sel,mul_zero]
    filter_upwards [hv] with z hz _
    exact W_false (hz.last h₁ h₂)
  · filter_upwards [hc] with v hv h₁ h₂
    let F := fun z:I => W h v.1 v.2 z
    have hi : Integrable F volume := ((Collapse.bbits c.blocks.meas).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))).int
    have he : (∫ z, F z) = ∫ z, (Ioi (lowerCut g)).indicator (1:I→ℝ) z +
        (Strip.band g).indicator F z := by
      apply integral_congr_ae
      filter_upwards [hv,volume.ae_ne (small g),volume.ae_ne (lowerCut g)] with z hz hn hn'
      rcases lt_or_gt_of_ne hn' with hy|hy
      · rw [indicator_of_notMem (show z∉Ioi (lowerCut g) from hy.not_gt),zero_add]
        rcases lt_or_gt_of_ne hn with hx|hx
        · rw [indicator_of_notMem (show z∉Strip.band g from fun e => hx.not_gt e.1)]
          exact W_false (hz.last h₂.1 hx)
        rw [indicator_of_mem (show z∈Strip.band g from ⟨hx,hy⟩)]
      rw [indicator_of_mem (show z∈Ioi (lowerCut g) from hy),
        indicator_of_notMem (show z∉Strip.band g from fun e => hy.not_gt e.2),add_zero]
      exact W_true (hz.high h₂.2 hy)
    erw [integral_add ((integrable_const (1:ℝ)).indicator (measurableSet_Ioi (a:=lowerCut g)))
      (hi.indicator (show MeasurableSet (Strip.band g) from measurableSet_Ioo)),integral_indicator_one measurableSet_Ioi,
      length,integral_indicator measurableSet_Ioo] at he
    exact (Collapse.int_out c.blocks.meas v).symm.trans he
  filter_upwards [ha] with v hv h₁
  rw [inX,inside (a:=0) a.term.sel,mul_zero]
  filter_upwards [hv] with z hz hz'
  exact W_false (hz.stop hz'.2 h₁)

#print axioms pins


end Colouring.Continuum.Residual.Mark
