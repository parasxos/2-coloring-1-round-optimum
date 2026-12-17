module

public import StrictTopWeight

@[expose] public section

/-!
Z04. Evaluate the bottom clone formula on the rank-reversed complement
of the flipped optimizer, whose ones have strict response. This argument
does not require equality of the old and new top plateaus.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

variable {f : Rule}

lemma strict_bottom (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < 1) (hb : Best 1 (event f)) :
    1-mean f-2*agreement volume f =
      ∫ p : I × I, max (wL f p.2+wR f p.1-1) 0 := by
  let G := fun p : I × I => max (wL f p.2+wR f p.1-1) 0
  have eg : ∀ᵐ p, contour f p = 1+G p := by
    filter_upwards [low_sign hf ha hr,
      (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (0:I)),
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae (volume.ae_ne (0:I))]
      with p hu hx hy
    unfold contour G
    change 0 < threshold f p ↔ wL f p.2 + wR f p.1 < 1 at hu
    by_cases k : 0 < threshold f p
    · have h : B f p.1 p.2 = 1 := by
        exact indicator_of_mem (show (p.1,p.2) ∈ centerLow f from Or.inr (Or.inr k)) _
      rw [h,max_eq_right (sub_nonpos.mpr (hu.mp k).le)]
      ring
    · have h : B f p.1 p.2 = 0 := by
        exact indicator_of_notMem
          (show (p.1,p.2) ∉ centerLow f from not_or.mpr ⟨hx,not_or.mpr ⟨hy,k⟩⟩) _
      rw [h,max_eq_left (sub_nonneg.mpr (le_of_not_gt (mt hu.mpr k)))]
      ring
  have mg : Measurable G :=
    ((((wL_meas hf ha).comp measurable_snd).add ((wR_meas hf ha).comp measurable_fst)).sub
      measurable_const).max measurable_const
  have ig : Integrable G volume := by
    apply Integrable.of_bound mg.aestronglyMeasurable 1
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ G p from le_max_right _ _)]
    exact max_le (by linarith only [(wL_box hf ha p.2).2,(wR_box hf ha p.1).2]) zero_le_one
  have e := bottom_best hf ha hr le_rfl hb
  rw [one_mul,← contour_integral hf ha,integral_congr_ae eg,
    integral_add (integrable_const 1) ig,integral_const,probReal_univ,one_smul] at e
  change 1 + (∫ p, G p) = 3*1*mean f - 4*J (event f) at e
  change _ = ∫ p, G p
  rw [agreement_event hf]
  linarith only [e]

theorem top_excess (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    mean (flipTies f)-2*agreement volume f = ∫ p, upperExcess f p := by
  have hg := dual_meas (flip_meas hf)
  have he := (dual_score (flip_meas hf)).1.trans (flip_score hf ha h)
  have hb : Best 1 (event (dualRule (flipTies f))) := by
    intro s hs
    have e := h.1 (decoder s) (decoder_meas hs).nullMeasurable
    simp only [point,tilt,decoder_score hs,← he,agreement_event hg] at e
    change _ ≤ 1*mean (dualRule (flipTies f))-J (event (dualRule (flipTies f)))
    linarith only [e]
  have e := strict_bottom hg (dual_alt (flip_alt ha)) (dual_flip_response hf ha h) hb
  rw [dual_weights (flip_meas hf) (flip_alt ha),integral_congr_ae (upper_gain_eq hf ha h),
    he,(dual_score (flip_meas hf)).2] at e
  linarith only [e]

#print axioms top_excess
end Colouring.Continuum
