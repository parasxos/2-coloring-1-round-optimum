module

public import StrictBottomWeight

@[expose] public section

/-!
Z04. Integrating the signed endpoint formula. No smoothness of the
one-sided traces or absence of atoms is assumed.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

def excessBottom (f : Rule) (p : I × I) :=
  max (1-(upperTrace f p.2:ℝ)-upperTrace (flipOuter f) p.1) 0

def contour (f : Rule) (p : I × I) :=
  wL f p.2 + B f p.1 p.2 + wR f p.1 -
    (B f p.1 p.2*wL f p.2 + B f p.1 p.2*wR f p.1)

theorem contour_excess (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, contour f p = 1 + excessBottom f p := by
  have e := strict_response hf h
  norm_num at e
  have hr := low_sign hf ha e
  filter_upwards [hr,bottom_weight_formula hf ha h,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (0:I)),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae (volume.ae_ne (0:I))]
    with p hu he hx hy
  unfold contour excessBottom
  rw [← he]
  change 0 < threshold f p ↔ wL f p.2 + wR f p.1 < 1 at hu
  by_cases k : 0 < threshold f p
  · have hb : B f p.1 p.2 = 1 := by
      exact indicator_of_mem (show (p.1,p.2) ∈ centerLow f from Or.inr (Or.inr k)) _
    rw [hb,max_eq_right (sub_nonpos.mpr (hu.mp k).le)]
    ring
  · have hb : B f p.1 p.2 = 0 := by
      exact indicator_of_notMem
        (show (p.1,p.2) ∉ centerLow f from not_or.mpr ⟨hx,not_or.mpr ⟨hy,k⟩⟩) _
    rw [hb,max_eq_left (sub_nonneg.mpr (le_of_not_gt (mt hu.mpr k)))]
    ring

private lemma unit_int {X : Type} [MeasureSpace X] [IsFiniteMeasure (volume : Measure X)]
    {u : X → ℝ} (hu : Measurable u) (hb : ∀ i, u i ∈ Icc (0:ℝ) 1) :
    Integrable u volume :=
  Integrable.of_bound hu.aestronglyMeasurable 1 (Eventually.of_forall fun i => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb i).1]; exact (hb i).2)

private lemma product_int {u v : I × I → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hb : ∀ i, u i ∈ Icc (0:ℝ) 1) (hc : ∀ i, v i ∈ Icc (0:ℝ) 1) :
    Integrable (fun p => u p*v p) volume :=
  unit_int (hu.mul hv) (fun i => ⟨mul_nonneg (hb i).1 (hc i).1,
    (mul_le_of_le_one_left (hc i).1 (hb i).2).trans (hc i).2⟩)

theorem contour_integral (hf : Measurable f) (ha : Alternating f) :
    (∫ p, contour f p) =
      ((∫ y, wL f y) + (∫ x, ∫ y, B f x y) + ∫ x, wR f x) -
      ((∫ x, ∫ y, B f x y*wL f y) + ∫ x, ∫ y, B f x y*wR f x) := by
  have ml : Measurable (fun p : I × I => wL f p.2) :=
    (wL_meas hf ha).comp measurable_snd
  have mr : Measurable (fun p : I × I => wR f p.1) :=
    (wR_meas hf ha).comp measurable_fst
  have mb : Measurable (fun p : I × I => B f p.1 p.2) :=
    measurable_const.indicator (centerLow_meas hf)
  have il := unit_int ml (fun _ => wL_box hf ha _)
  have ir := unit_int mr (fun _ => wR_box hf ha _)
  have ib := unit_int mb (fun _ => ind_bounds _ _)
  have lb := product_int mb ml (fun _ => ind_bounds _ _) (fun _ => wL_box hf ha _)
  have rb := product_int mb mr (fun _ => ind_bounds _ _) (fun _ => wR_box hf ha _)
  unfold contour
  erw [integral_sub ((il.add ib).add ir) (lb.add rb),integral_add (il.add ib) ir,
    integral_add il ib,integral_add lb rb]
  rw [Measure.volume_eq_prod] at il ir ib lb rb ⊢
  erw [integral_prod _ il,integral_prod _ ib,integral_prod _ ir,integral_prod _ lb,
    integral_prod _ rb]
  simp

theorem bottom_integral (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ((∫ y, wL f y) + (∫ x, ∫ y, B f x y) + ∫ x, wR f x) -
      ((∫ x, ∫ y, B f x y*wL f y) + ∫ x, ∫ y, B f x y*wR f x) =
    1 + ∫ p, excessBottom f p := by
  have m : Measurable (excessBottom f) := by
    have l := (upperTrace_mono ha).measurable.subtype_val
    have r := (upperTrace_mono (flipOuter_alt ha)).measurable.subtype_val
    exact ((measurable_const.sub (l.comp measurable_snd)).sub
      (r.comp measurable_fst)).max measurable_const
  have i : Integrable (excessBottom f) volume := by
    apply unit_int m
    intro p
    exact ⟨le_max_right _ _,max_le (by linarith only [(upperTrace f p.2).2.1,
      (upperTrace (flipOuter f) p.1).2.1]) zero_le_one⟩
  rw [← contour_integral hf ha,integral_congr_ae (contour_excess hf ha h),
    integral_add (integrable_const 1) i,integral_const,probReal_univ,one_smul]

theorem bottom_excess (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    1-mean f-2*agreement volume f = ∫ p, excessBottom f p := by
  have hr := strict_response hf h
  norm_num at hr
  have e := bottom_best hf ha hr le_rfl (minimal_best hf h)
  rw [one_mul,bottom_integral hf ha h] at e
  change 1 + (∫ p, excessBottom f p) = 3*1*mean f - 4*Tree.J (event f) at e
  rw [agreement_event hf]
  linarith only [e]

#print axioms bottom_excess
end Colouring.Continuum
