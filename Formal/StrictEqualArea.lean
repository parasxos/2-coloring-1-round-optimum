module

public import StrictEqualPlateau
public import TreeArea

@[expose] public section


/-! E02. The low square identity and the two areas of excess widths.
This uses the actual j and allows a positive H at this stage. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

variable {f : Rule}
namespace ZPlateau

lemma width_trace (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ i, i < lowerCut f → width f i = (upperTrace f i:ℝ)-q f := by
  filter_upwards [weight_bounds hf ha h] with i hi
  intro l
  unfold width q
  rw [hi.2 l]
  ring

lemma width_range (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ i, i < lowerCut f → width f i ∈ Icc 0 (1-q f) := by
  filter_upwards [width_trace hf ha h,volume.ae_ne (0:I)] with i hi hn
  intro l
  rw [hi l]
  exact ⟨sub_nonneg.mpr (lowerCut_le_upperTrace _ (lt_of_le_of_ne i.2.1 (Ne.symm hn))),
    sub_le_sub_right (upperTrace f i).2.2 _⟩

lemma area_nonneg (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    0 ≤ area f := by
  apply setIntegral_nonneg_ae measurableSet_Iio
  filter_upwards [width_range hf ha h] with i hi
  exact fun l => (hi l).1

def widthSum (f : Rule) (p : I × I) := width f p.2 + width (flipOuter f) p.1

lemma widthSum_int (hf : Measurable f) (ha : Alternating f) :
    Integrable (widthSum f) volume := ((width_int hf ha).comp_snd volume).add
      ((width_int (flipOuter_meas hf) (flipOuter_alt ha)).comp_fst volume)

lemma rect_add {F G : I → ℝ} (f : Rule) (iF : Integrable F volume) (iG : Integrable G volume) :
    (∫ p in lowRect f, F p.2+G p.1) =
      t f*(∫ i in Iio (lowerCut f), F i) + q f*(∫ i in Iio (lowerCut (flipOuter f)), G i) := by
  have i₁ : Integrable (fun p : I × I => F p.2) volume := iF.comp_snd volume
  have i₂ : Integrable (fun p : I × I => G p.1) volume := iG.comp_fst volume
  rw [integral_add i₁.integrableOn i₂.integrableOn,lowRect,Measure.volume_eq_prod,
    setIntegral_prod _ i₁.integrableOn,setIntegral_prod _ i₂.integrableOn]
  simp only [setIntegral_const,smul_eq_mul,massIio,integral_const_mul]
  rfl

lemma widthSum_eq (hf : Measurable f) (ha : Alternating f) :
    (∫ p in lowRect f, widthSum f p) = t f*area f + q f*area (flipOuter f) :=
  rect_add f (width_int hf ha) (width_int (flipOuter_meas hf) (flipOuter_alt ha))

lemma pen_value (f : Rule) (p : I × I) :
    penFn f 1 p = max (widthSum f p-u f) 0 := by
  unfold penFn widthSum width u t q
  rw [wR_eq]
  congr 1
  ring

lemma j_square (h : Selected f) :
    j f = ∫ p in lowRect f, u f-widthSum f p+penFn f 1 p := by
  rw [j,bottom_excess h.meas h.alt h.min,← integral_indicator (lowRect_meas _)]
  apply integral_congr_ae
  filter_upwards [bottom_weight_formula h.meas h.alt h.min,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (volume.ae_ne (lowerCut (flipOuter f))),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (volume.ae_ne (lowerCut f))] with p hw hx hy
  unfold excessBottom
  rw [← hw]
  by_cases hp : p ∈ lowRect f
  · rw [indicator_of_mem hp,pen_value]
    have eq : wL f p.2 + wR f p.1 - 1 = u f-widthSum f p := by
      unfold u widthSum width t q
      rw [wR_eq]
      ring
    rw [eq]
    rcases le_total (widthSum f p) (u f) with e|e
    · rw [max_eq_left (sub_nonneg.mpr e),max_eq_right (sub_nonpos.mpr e),add_zero]
    · rw [max_eq_right (sub_nonpos.mpr e),max_eq_left (sub_nonneg.mpr e)]; ring
  rw [indicator_of_notMem hp]
  apply max_eq_right
  rcases not_and_or.mp (show ¬(p.1 < lowerCut (flipOuter f) ∧ p.2 < lowerCut f) from hp)
    with e|e
  · rw [wR_eq,wL_above (flipOuter_alt h.alt) (lt_of_le_of_ne (le_of_not_gt e) (Ne.symm hx))]
    linarith only [(wL_box h.meas h.alt p.2).2]
  · rw [wL_above h.alt (lt_of_le_of_ne (le_of_not_gt e) (Ne.symm hy))]
    linarith only [(wR_box h.meas h.alt p.1).2]

end ZPlateau

theorem Selected.area_identity (h : Selected f) :
    j f = scale f - t f*area f - q f*area (flipOuter f) + penalty f 1 := by
  have iw := widthSum_int h.meas h.alt
  have ip := pen_int h.meas h.alt 1
  have e : volume.real (lowRect f) = t f*q f := by rw [lowRect,Tree.vprod,massIio,massIio]; rfl
  erw [j_square h,integral_add ((integrable_const (u f)).sub iw).integrableOn ip.integrableOn,
    integral_sub (integrable_const _) iw.integrableOn,widthSum_eq h.meas h.alt,
    setIntegral_const,smul_eq_mul,e,pen_rect h.meas h.alt,scale]
  ring

#print axioms Selected.area_identity
end Colouring.Continuum
