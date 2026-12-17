module

public import SharpEdgeLayer

@[expose] public section


/-! The area charged by the second ordered comparison is exactly
the excess of the old trace over its projection on the initial part. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

def upperRank (f : Rule) : I := ⟨upperCut f,upperCut_box f⟩
def upperArea (f : Rule) := ∫ z in Iio (upperRank f), max ((upperTrace f z:ℝ) - upperCut f) 0

lemma dual_short_area (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    shortArea (dualSwap f) (lowerCut (dualSwap f)) =
      (1-upperCut f)*upperCut f - upperArea f := by
  let L := upperRank f
  let c := lowerCut (dualSwap f)
  have hc : c = σ L := Subtype.ext (dualSwap_q hf ha h)
  have he : shortArea (dualSwap f) c = ∫ x in Ioi L, inverseTrace f x := by
    rw [shortArea_eq (dualSwap_alt ha),← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi]
    let k := (Iio c).indicator (fun z => 1-(upperTrace (dualSwap f) z:ℝ))
    have mk : Measurable k := (measurable_const.sub
      (upperTrace_mono (dualSwap_alt ha)).measurable.subtype_val).indicator measurableSet_Iio
    have hg : (∫ z, k z) = ∫ z, k (σ z) := by
      erw [← integral_map unitInterval.measurePreserving_symm.aemeasurable mk.aestronglyMeasurable,
        unitInterval.measurePreserving_symm.map_eq]
    refine hg.trans (integral_congr_ae ?_)
    filter_upwards [dualSwap_upper hf ha h] with z hz
    have hc' : σ z ∈ Iio c ↔ z ∈ Ioi L := by
      simp only [mem_Iio,hc,unitInterval.symm_lt_symm,mem_Ioi]
    unfold k
    by_cases h' : z ∈ Ioi L
    · rw [indicator_of_mem (hc'.mpr h'),indicator_of_mem h',hz,sub_sub_cancel]
    rw [indicator_of_notMem (mt hc'.mp h'),indicator_of_notMem h']
  have hh : (∫ x in Ioi L, inverseTrace f x) =
      ∫ x in Ioi L, min (L:ℝ) (inverseTrace f x) := by
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards [volume.ae_ne (1:I)] with x hx
    intro _
    exact (min_eq_right (le_upper_cut (lt_of_le_of_ne x.2.2 hx))).symm
  have he' : (∫ z in Iio L, 1-max (L:ℝ) (upperTrace f z:ℝ)) =
      ∫ z in Iio L, (1-(L:ℝ)) - max ((upperTrace f z:ℝ)-(L:ℝ)) 0 := by
    apply setIntegral_congr_fun measurableSet_Iio
    intro z _
    dsimp only
    rcases le_total (upperTrace f z:ℝ) L with h|h
    · rw [max_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring
  have im : Integrable (fun z => max ((upperTrace f z:ℝ)-(L:ℝ)) 0) volume :=
    PairStep.price_int (((upperTrace_mono ha).measurable.subtype_val.sub measurable_const).max
      measurable_const) (fun z => ⟨le_max_right _ _,max_le
        ((sub_le_self _ L.2.1).trans (upperTrace f z).2.2) zero_le_one⟩)
  change shortArea (dualSwap f) c = _
  rw [he,hh,short_layer ha,he',integral_sub (integrable_const _) im.integrableOn,
    setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Iio,
    ENNReal.toReal_ofReal L.2.1,mul_comm]
  rfl

lemma dual_inverse_bound (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {x y : I} (hx : x < σ y) :
    inverseTrace (dualSwap f) y ≤ 1 - (upperTrace f x:ℝ) := by
  have he := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae (dualSwap_upper hf ha h)
  have hm : {z | upperTrace (dualSwap f) z ≤ y} ≤ᵐ[volume] Iic (σ (upperTrace f x)) := by
    filter_upwards [he] with z hz
    intro hh
    rw [unitInterval.symm_symm] at hz
    have hh' : (upperTrace (dualSwap f) z:ℝ) ≤ y := hh
    have h₀ : (x:ℝ) < inverseTrace f (σ z) := by
      linarith only [hz,hh',show (x:ℝ) < 1-(y:ℝ) from hx]
    have h₁ := le_of_lt_inverseTrace ha h₀
    exact (unitInterval.symm_symm z).symm.trans_le (unitInterval.symm_le_symm.mpr h₁)
  have hp := len_ae hm
  rw [measureReal_def volume (Iic _),unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (σ (upperTrace f x)).2.1] at hp
  exact hp

#print axioms dual_short_area
#print axioms dual_inverse_bound
end Colouring.Continuum
