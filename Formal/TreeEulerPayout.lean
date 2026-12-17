module

public import TreeEulerRegions

@[expose] public section


/-! R10. Reassign the constant part of the HX contribution to the HH
interface. The HX term then vanishes at every strip rank. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)

variable {g h : Rule}

def extPay (g : Rule) :=
  Large.gap g*(t g*q g*q g + t g*(1-t g)*q g + q g*(1-q g)+(1-q g))

lemma integrate_regions (hg : Selected g) (hh : Measurable h) :
    (∫ p, regions g h p) =
      extPay g + (∫ p in high g ×ˢ high g, HH g h p) +
      (∫ p in high g ×ˢ Strip.band g, HX g h p) +
      (∫ p in Strip.band g ×ˢ Strip.band g, XX g h p) := by
  have ha : MeasurableSet (low g ×ˢ before g) := measurableSet_Iio.prod measurableSet_Iio
  have hb : MeasurableSet (low g ×ˢ Strip.band g) := measurableSet_Iio.prod measurableSet_Ioo
  have hc : MeasurableSet (before g ×ˢ high g) := measurableSet_Iio.prod measurableSet_Ioi
  have hd : MeasurableSet (Strip.band g ×ˢ high g) := measurableSet_Ioo.prod measurableSet_Ioi
  have he : MeasurableSet (high g ×ˢ high g) := measurableSet_Ioi.prod measurableSet_Ioi
  have hf : MeasurableSet (high g ×ˢ Strip.band g) := measurableSet_Ioi.prod measurableSet_Ioo
  have hu : MeasurableSet (Strip.band g ×ˢ Strip.band g) := measurableSet_Ioo.prod measurableSet_Ioo
  have i₁ := (integrable_const (μ:=volume) (Large.gap g*q g)).indicator ha
  have i₂ := (integrable_const (μ:=volume) ((1-t g)*q g)).indicator hb
  have i₃ := (integrable_const (μ:=volume) (Large.gap g)).indicator hc
  have i₄ := (integrable_const (μ:=volume) (1:ℝ)).indicator hd
  have i₅ := (HH_bd g hh).int.indicator he
  have i₆ := (HX_bd g hh).int.indicator hf
  have i₇ := (XX_bd g hh).int.indicator hu
  have j₂ := i₁.add i₂
  have j₃ := j₂.add i₃
  have j₄ := j₃.add i₄
  have j₅ := j₄.add i₅
  have j₆ := j₅.add i₆
  unfold regions
  erw [integral_add j₆ i₇,integral_add j₅ i₆,integral_add j₄ i₅,integral_add j₃ i₄,
    integral_add j₂ i₃,integral_add i₁ i₂]
  rw [integral_indicator ha,integral_indicator hb,integral_indicator hc,
    integral_indicator hd,integral_indicator he,integral_indicator hf,integral_indicator hu]
  simp only [setIntegral_const,smul_eq_mul,Tree.vprod,low,before,high,band_mass hg,
    ResetData.length,massIio,extPay,Large.gap,small,q,t]
  ring

lemma in_high (hh : Measurable h)
    (ho : ∀ᵐ v:T, v.1<lowerCut g → lowerCut g<v.2.1 → h v≠true) :
    (∫ p in high g ×ˢ Strip.band g, N h p.1 p.2) =
      ∫ p in high g ×ˢ high g, outX g h p := by
  have hs : (∫ p in high g ×ˢ Strip.band g, N h p.1 p.2) =
      ∫ p in high g ×ˢ Strip.band g, ∫ z in high g, W h z p.1 p.2 := by
    refine setIntegral_congr_ae (measurableSet_Ioi.prod measurableSet_Ioo) ?_
    filter_upwards [ae_before ho] with p hp hv
    rw [← N_integral hh,← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards [hp,volume.ae_ne (lowerCut g)] with z hz hn
    by_cases h : z ∈ high g
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    exact W_zero (hz (lt_of_le_of_ne (le_of_not_gt h) hn) hv.1)
  have h₁ : Bounded (fun p:Pair => ∫ z in high g, W h z p.1 p.2) := by
    have hu := ((Collapse.bbits hh).comp (show Measurable (Prod.swap:Pair×I→T) from measurable_swap))
    let S := {v:Pair × I | v.2∈high g}
    have he : (fun p:Pair => ∫ z in high g, W h z p.1 p.2) =
        fun p => ∫ z:I, S.indicator (fun v => W h v.2 v.1.1 v.1.2) (p,z) := by
      funext p
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z∈high g
      · rw [indicator_of_mem hz,indicator_of_mem (show (p,z)∈S from hz)]
      rw [indicator_of_notMem hz,indicator_of_notMem (show (p,z)∉S from hz)]
    rw [he]
    exact (hu.indicator (show MeasurableSet S from measurableSet_Ioi.preimage measurable_snd)).row
  rw [hs,Measure.volume_eq_prod,setIntegral_prod _ h₁.int.integrableOn,
    setIntegral_prod _ (outX_bd g hh).int.integrableOn]
  have hw : (∫ x in high g, ∫ y in Strip.band g, ∫ z in high g, W h z x y) =
      ∫ x in high g, ∫ z in high g, outX g h (z,x) := by
    apply integral_congr_ae
    filter_upwards with x
    refine integral_integral_swap (f:=fun y z => W h z x y) ?_
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ((Collapse.bbits hh).comp (measurable_snd.prodMk
      (measurable_const.prodMk measurable_fst))).int.integrableOn
  rw [hw]
  refine integral_integral_swap (f:=fun x y => outX g h (y,x)) ?_
  rw [Measure.prod_restrict,← Measure.volume_eq_prod]
  exact ((outX_bd g hh).comp measurable_swap).int.integrableOn

#print axioms in_high
end Colouring.Continuum.Residual.Mark
