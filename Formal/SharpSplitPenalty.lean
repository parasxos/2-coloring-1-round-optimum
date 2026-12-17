module

public import SharpCommonArea

@[expose] public section


/-! Localize the positive part of the low interaction to the two
strips separately, retaining the product estimate on each strip. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ}

def commonPenalty (f : Rule) (τ : ℝ) :=
  ∫ x in Iio (lowerCut (flipOuter f)), ∫ y in Iio (lowerCut (flipOuter f)), penFn f τ (x,y)

def extraPenalty (f : Rule) (τ : ℝ) :=
  ∫ x in Iio (lowerCut (flipOuter f)), ∫ y in Ico (lowerCut (flipOuter f)) (lowerCut f),
    penFn f τ (x,y)

private lemma split_strips {t q : I} (ht : t ≤ q) :
    Iio q = Iio t ∪ Ico t q := by
  ext x
  simp only [mem_Iio,mem_union,mem_Ico]
  exact ⟨fun h => (lt_or_ge x t).imp_right (fun h' => ⟨h',h⟩),
    fun h => h.elim (fun h' => h'.trans_le ht) And.right⟩

theorem Onset.split_penalty (o : Onset τ f) :
    penalty f τ = commonPenalty f τ + extraPenalty f τ := by
  let t := lowerCut (flipOuter f)
  let q := lowerCut f
  have he : lowRect f = (Iio t ×ˢ Iio t) ∪ (Iio t ×ˢ Ico t q) := by
    change Iio t ×ˢ Iio q = _
    rw [split_strips o.orient,prod_union]
  have hd : Disjoint (Iio t ×ˢ Iio t) (Iio t ×ˢ Ico t q) :=
    disjoint_left.mpr fun _ h h' => (show _ < t from h.2).not_ge h'.2.1
  have hi := pen_int o.meas o.alt τ
  rw [← pen_rect o.meas o.alt,he,setIntegral_union hd (measurableSet_Iio.prod measurableSet_Ico)
    hi.integrableOn hi.integrableOn,Measure.volume_eq_prod,setIntegral_prod _ hi.integrableOn,setIntegral_prod _ hi.integrableOn]
  rfl

private theorem penalty_region (o : Onset τ f) {S : Set I}
    (hm : MeasurableSet S) (hs : S ⊆ Iio (lowerCut f)) :
    let K := 1-(lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ)+(1-τ)
    K*(∫ x in Iio (lowerCut (flipOuter f)), ∫ y in S, penFn f τ (x,y)) ≤
      (∫ y in S, width f y)*area (flipOuter f) := by
  intro K
  let t := lowerCut (flipOuter f)
  have hl := width_int o.meas o.alt
  have hr := width_int (flipOuter_meas o.meas) (flipOuter_alt o.alt)
  have hi := pen_int o.meas o.alt τ
  have hx : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  have hy : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
  obtain ⟨hn,hb,hw,hv⟩ := o.widths
  have hh : (∫ p in Iio t ×ˢ S, K*penFn f τ p) ≤
      ∫ p in Iio t ×ˢ S, width (flipOuter f) p.1 * width f p.2 := by
    refine setIntegral_mono_on_ae (hi.const_mul K).integrableOn (hr.mul_prod hl).integrableOn
      (measurableSet_Iio.prod hm) ?_
    filter_upwards [hx.quasiMeasurePreserving.tendsto_ae.eventually hv,
      hy.quasiMeasurePreserving.tendsto_ae.eventually hw] with p h₁ h₂
    intro hp
    have he : penFn f τ p = max (width (flipOuter f) p.1 + width f p.2 - K) 0 := by
      unfold penFn width K
      rw [wR_eq]
      congr 1
      ring
    rw [he]
    rcases le_total (width (flipOuter f) p.1 + width f p.2 - K) 0 with h|h
    · rw [max_eq_right h,mul_zero]
      exact mul_nonneg (hb _) (hn _)
    · rw [max_eq_left h]
      have h' : width (flipOuter f) p.1 ≤ K := h₁ hp.1
      have h'' : width f p.2 ≤ K := h₂ (hs hp.2)
      linarith only [mul_nonneg (sub_nonneg.mpr h') (sub_nonneg.mpr h'')]
  rw [integral_const_mul,Measure.volume_eq_prod,setIntegral_prod _ hi.integrableOn,
    setIntegral_prod_mul] at hh
  exact hh.trans_eq (mul_comm _ _)

theorem Onset.penalty_regions (o : Onset τ f) :
    let K := 1-(lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ)+(1-τ)
    0 ≤ commonPenalty f τ ∧ 0 ≤ extraPenalty f τ ∧
    K*commonPenalty f τ ≤ commonArea f*area (flipOuter f) ∧
    K*extraPenalty f τ ≤ (area f-commonArea f)*area (flipOuter f) := by
  have h₁ := penalty_region o measurableSet_Iio (Iio_subset_Iio o.orient)
  have h₂ := penalty_region o (measurableSet_Ico (a := lowerCut (flipOuter f))
    (b := lowerCut f)) (fun _ h => h.2)
  have hi := width_int o.meas o.alt
  have he : area f-commonArea f = ∫ y in Ico (lowerCut (flipOuter f)) (lowerCut f), width f y := by
    have hd : Disjoint (Iio (lowerCut (flipOuter f))) (Ico (lowerCut (flipOuter f)) (lowerCut f)) :=
      disjoint_left.mpr fun _ h h' => (show _ < _ from h).not_ge h'.1
    rw [area,commonArea,split_strips o.orient,
      setIntegral_union hd measurableSet_Ico hi.integrableOn hi.integrableOn,add_sub_cancel_left]
  rw [he]
  exact ⟨integral_nonneg (fun _ => integral_nonneg (fun _ => le_max_right _ _)),
    integral_nonneg (fun _ => integral_nonneg (fun _ => le_max_right _ _)),h₁,h₂⟩

#print axioms Onset.split_penalty
#print axioms Onset.penalty_regions
end Colouring.Continuum
