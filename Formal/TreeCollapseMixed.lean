module

public import TreeCollapseLow
public import SharpSplitPenalty

@[expose] public section


/-!
F03. Evaluate the separated perturbation at the original prices.
The changed middle law restricts to the initial class, while both
outer densities reduce to minus one on every contributing triple.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

lemma t_above (a : Onset τ f) (hs : (s:ℝ) = 1-τ) : s < t f :=
  hs.trans_lt a.cuts.2.2.2.1

lemma s_pos (a : Onset τ f) (hs : (s:ℝ) = 1-τ) : 0 < s :=
  (sub_pos.mpr a.lt).trans_eq hs.symm

lemma outgoing_start (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ y : I, y < q f → ∀ i : I, 0 < i → i < s → Y f (i,y) = wL f y := by
  filter_upwards [a.inverse_widths.1,low_outgoing_le a.alt a.response] with y hy hy'
  intro h i hi hi'
  have he := hy h
  unfold width at he
  refine le_antisymm ((hy' i ((show (i:ℝ) < s from hi').trans_eq hs)).trans ?_)
    (wL_below a.meas a.alt hi y)
  linarith only [he]

lemma incoming_start (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ x : I, x < t f → ∀ i : I, 0 < i → i < s → n f (x,i) = wR f x := by
  filter_upwards [a.inverse_widths.2,
    low_outgoing_le (flipOuter_alt a.alt) (flipOuter_response a.response)] with x hx hx'
  intro h i hi hi'
  have he := hx h
  unfold width at he
  refine le_antisymm ((hx' i ((show (i:ℝ) < s from hi').trans_eq hs)).trans ?_)
    (wR_below a.meas a.alt hi x)
  rw [wR_eq]
  linarith only [he]

lemma middle_price (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, p.1 < t f → p.2.2 < q f → p.2.1 < s →
      cost₂ τ f p = penFn f τ (p.1,p.2.2) := by
  filter_upwards [a.response,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (I × I)))).ae (incoming_start a hs),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae (outgoing_start a hs)),
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (0:I)))]
    with p hp hx hy hi
  intro hl hr h
  have hi' : 0 < p.2.1 := lt_of_le_of_ne p.2.1.2.1 hi.symm
  have he : τ-wL f p.2.2-wR f p.1 = τ-incident f p := by
    change _ = τ-(n f (p.1,p.2.1)+Y f (p.2.1,p.2.2))
    rw [hx hl _ hi' h,hy hr _ hi' h]
    ring
  change bits f p * (τ-incident f p) = max (τ-wL f p.2.2-wR f p.1) 0
  rw [he]
  by_cases e : incident f p < τ
  · have hu : p ∈ event f := hp.mpr e
    rw [bits,indicator_of_mem hu,Pi.one_apply,one_mul,max_eq_left (sub_nonneg.mpr e.le)]
  have hu : p ∉ event f := mt hp.mp e
  rw [bits,indicator_of_notMem hu,zero_mul,max_eq_right (sub_nonpos.mpr (le_of_not_gt e))]

lemma start_empty (a : Onset τ f) (hs : (s:ℝ) = 1-τ) {p : T}
    (hi : 0 < p.2.1) (hx : p.1 < t f) (hy : p.2.2 < q f) (he : f p = true) :
    s ≤ p.1 ∧ s ≤ p.2.2 := by
  obtain ⟨hl,hr⟩ := a.cuts.2.2.2.2.2
  have hp := threshold_pos a.alt hi he
  exact ⟨le_of_not_gt fun h => hp.ne' (hl _ _ ((show (p.1:ℝ) < s from h).trans_eq hs) hy),
    le_of_not_gt fun h => hp.ne' (hr _ _ hx ((show (p.2.2:ℝ) < s from h).trans_eq hs))⟩

def restricted (f : Rule) (τ : ℝ) :=
  (Iio (t f) ×ˢ Iio (t f)).indicator (penFn f τ)

lemma mixed_ae (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    ∀ᵐ p : T, mixed (shift s (t f)) p * cost₂ τ f p =
      ((t f:ℝ)/s)*start s p.2.1*restricted f τ (p.1,p.2.2) := by
  have st := (t_above a hs).le
  filter_upwards [middle_price a hs,no_middle a,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      ((Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (volume.ae_ne (0:I)))]
    with p hp hm hi
  by_cases h : p.1 < t f ∧ p.2.2 < t f
  · rw [restricted,indicator_of_mem (show (p.1,p.2.2) ∈ Iio (t f) ×ˢ Iio (t f) from h)]
    have hy := h.2.trans_le a.orient
    rcases lt_or_ge p.2.1 s with he|he
    · rw [← hp h.1 hy he]
      by_cases hl : f p = true
      · obtain ⟨hx,hy'⟩ := start_empty a hs (lt_of_le_of_ne p.2.1.2.1 hi.symm) h.1 hy hl
        simp only [mixed,W,shift,start_out hx,start_out hy',start_mem h.1,start_mem h.2,
          start_mem (he.trans_le st)]
        ring
      have hl' : p ∉ event f := hl
      simp [cost₂,bits,hl']
    rw [start_out he,mul_zero,zero_mul]
    by_cases hl : f p = true
    · simp only [mixed,W,shift,start_out he,start_mem (hm h.1 h.2 hl)]
      ring
    have hl' : p ∉ event f := hl
    simp [cost₂,bits,hl']
  rw [restricted,indicator_of_notMem (show (p.1,p.2.2) ∉ Iio (t f) ×ˢ Iio (t f) from h),mul_zero]
  rcases not_and_or.mp h with e|e
  · rw [mixed,shift_out st (le_of_not_gt e),zero_mul,zero_mul,zero_mul]
  rw [mixed,shift_out st (le_of_not_gt e),mul_zero,zero_mul,zero_mul]

lemma mixed_integral (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    (∫ p, mixed (shift s (t f)) p * cost₂ τ f p) = (t f:ℝ) * commonPenalty f τ := by
  have mp : MeasurePreserving (fun p : T => (p.2.1,p.1,p.2.2)) volume volume :=
    volume_preserving_prodAssoc.comp
      ((Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)).comp
        (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc))
  let G := fun p : T => ((t f:ℝ)/s)*start s p.1*restricted f τ p.2
  have hi : Integrable (restricted f τ) volume :=
    (pen_int a.meas a.alt τ).indicator (measurableSet_Iio.prod measurableSet_Iio)
  have ig : Integrable G volume := ((bstart s).int.const_mul _).mul_prod hi
  have hr : (∫ p, restricted f τ p) = commonPenalty f τ := by
    rw [restricted,integral_indicator (measurableSet_Iio.prod measurableSet_Iio),
      Measure.volume_eq_prod,setIntegral_prod _ (pen_int a.meas a.alt τ).integrableOn]
    rfl
  rw [integral_congr_ae (mixed_ae a hs)]
  change (∫ p : T, G (p.2.1,p.1,p.2.2)) = _
  rw [← integral_map mp.aemeasurable (f := G) (by rw [mp.map_eq]; exact ig.aestronglyMeasurable),mp.map_eq]
  unfold G
  rw [Measure.volume_eq_prod,integral_prod_mul (fun i => ((t f:ℝ)/s)*start s i) (restricted f τ),
    integral_const_mul,start_val,hr,div_mul_cancel₀ _ (show (0:ℝ) < s from s_pos a hs).ne']

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.mixed_integral
