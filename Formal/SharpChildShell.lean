module

public import SharpChildDividend
public import TreeWeightedSelected

@[expose] public section


/-! W10. Integrate the two chords separately. Both are normalized
by the same nonzero plateau area, independent of the orientation. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open Colouring.Continuum.Action ZPlateau
open Collapse (Bounded)
variable {f : Rule} {r w : I}

namespace Balance
theorem bill_estimate (hf : Measurable f) (ha : Alternating f)
    (hr : r<lowerCut f) (hw : lowerCut f ≤ w) (hc : (w:ℝ)<plateauCut f)
    (hl : ∀ᵐ z:I, z<r → upperTrace f z ≤ w) :
    charge f r w ≤ bill f r w * volume.real (hiC f) := by
  have hh : (∫ x, factor f r w x) =
      (plateauCut f-w)*slope f r+(∫ x in Ioi (lowerCut f), exc f x) := by
    unfold factor
    rw [integral_add ((integrable_const _).indicator measurableSet_Ioc)
      ((exc_int _).indicator measurableSet_Ioi),integral_indicator measurableSet_Ioc,
      integral_indicator measurableSet_Ioi,setIntegral_const,smul_eq_mul,measureReal_def,
      unitInterval.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (show (w:ℝ)≤tip f from hc.le))]
    rfl
  have hm := hiC_meas hf
  have hi := ((factor_bd f r w).comp (measurable_fst (β:=I))).mul
    ((Balance.row_bd hm).comp measurable_snd)
  have he : (∫ p : Pair, factor f r w p.1 * row (hiC f) p.2) =
      (∫ x, factor f r w x) * volume.real (hiC f) := by
    rw [Measure.volume_eq_prod,integral_prod _ hi.int]
    simp only [integral_const_mul,row_mass hm,integral_mul_const]
    rfl
  rw [bill,div_mul_eq_mul_div,le_div_iff₀ (cap_pos hr),← hh,← he,charge,
    ← integral_indicator (missing_meas hf w),← integral_mul_const]
  exact integral_mono_ae (((price_bd hf r).indicator (missing_meas hf w)).int.mul_const _) hi.int
    (dividend hf ha hr hw hl)

theorem compare (hf : Measurable f) (ha : Alternating f)
    (hr : r<lowerCut f) (hr' : r<lowerCut (flipOuter f))
    (hw : lowerCut f ≤ w) (hw' : lowerCut (flipOuter f) ≤ w)
    (hc : (w:ℝ)<plateauCut f) (hc' : (w:ℝ)<plateauCut (flipOuter f))
    (hl : ∀ᵐ z:I, z<r → upperTrace f z ≤ w)
    (hl' : ∀ᵐ z:I, z<r → upperTrace (flipOuter f) z ≤ w)
    (hn : volume (hiC f) ≠ 0)
    (h : Tree.actionScore (1-(r:ℝ)) f (testTop (Tree.top f) w) ≤
      Tree.actionScore (1-(r:ℝ)) f (Tree.top f)) :
    2*(1-(w:ℝ))-(1-(r:ℝ)) ≤ bill (flipOuter f) r w + bill f r w := by
  have hs := (both hf ha hc hc' h).trans (add_le_add
    (bill_estimate (flipOuter_meas hf) (flipOuter_alt ha) hr' hw' hc' hl')
    (bill_estimate hf ha hr hw hc hl))
  rw [flip_mass hf,← add_mul] at hs
  exact le_of_mul_le_mul_right hs (ENNReal.toReal_pos hn (measure_ne_top _ _))
end Balance

theorem shell (hf : Measurable f) (ha : Alternating f)
    (hr : r<lowerCut f) (hr' : r<lowerCut (flipOuter f))
    (hw : lowerCut f ≤ w) (hw' : lowerCut (flipOuter f) ≤ w)
    (hc : (w:ℝ)<plateauCut f) (hc' : (w:ℝ)<plateauCut (flipOuter f))
    (hl : ∀ᵐ z:I, z<r → upperTrace f z ≤ w)
    (hl' : ∀ᵐ z:I, z<r → upperTrace (flipOuter f) z ≤ w)
    (hn : volume (hiC f) ≠ 0)
    (h : Tree.actionScore (1-(r:ℝ)) f (testTop (Tree.top f) w) ≤
      Tree.actionScore (1-(r:ℝ)) f (Tree.top f)) :
    2*(1-(w:ℝ))-(1-(r:ℝ)) ≤
      ((plateauCut (flipOuter f)-w)*max (1-plateauCut f-(t f-r)) 0+total (flipOuter f))/
        max (1-plateauCut f) (t f-r) +
      ((plateauCut f-w)*max (1-plateauCut (flipOuter f)-(q f-r)) 0+total f)/
        max (1-plateauCut (flipOuter f)) (q f-r) := by
  rw [← exc_total ha,← exc_total (flipOuter_alt ha)]
  exact Balance.compare hf ha hr hr' hw hw' hc hc' hl hl' hn h

#print axioms shell
end Colouring.Continuum.WeightedLayer
