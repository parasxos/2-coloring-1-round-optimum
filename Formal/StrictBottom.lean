module

public import StrictFlipResult
public import TreeContact

@[expose] public section

/-!
Z03. Bottom inversion via the two degree relations on almost every pair.
The lower interval may be empty. No positivity assumption on either cut
or either extreme band is used.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

theorem flipOuter_minimal (hf : Measurable f) (h : Minimal 0 f) : Minimal 0 (flipOuter f) := by
  obtain ⟨_,m,j⟩ := Tree.reverse_moments (event_meas hf)
  have e : point (flipOuter f) = point f := by
    unfold point
    rw [agreement_event hf,agreement_event (flipOuter_meas hf)]
    change (1-2*Tree.M (Tree.reverse (event f))+2*Tree.J (Tree.reverse (event f)),
      Tree.M (Tree.reverse (event f))) =
      (1-2*Tree.M (event f)+2*Tree.J (event f),Tree.M (event f))
    rw [m,j]
  constructor
  · rw [e]; exact h.1
  · rw [e]
    exact fun g hg he => m.trans_le (h.2 g hg he)

theorem low_hit {x : I} (hx : 0 < x) {P : I → Prop} (hp : ∀ᵐ i, P i) :
    ∃ i ∈ Ioo (0:I) x, P i := by
  have e : volume (Ioo (0:I) x) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
  exact Measure.exists_mem_of_measure_ne_zero_of_ae e (ae_restrict_of_ae hp)

theorem trace_pair (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, (p.1 < lowerTrace f p.2 → upperTrace f p.1 ≤ p.2) ∧
      (lowerTrace f p.1 = 0 → upperTrace f p.1 < p.2 → p.1 ≤ lowerTrace f p.2) := by
  filter_upwards [full_implies_zero hf h, trace_zero_degree hf ha h] with p e he
  constructor
  · exact fun u => le_of_outDeg_zero ha (e.1 (inDeg_one_of_lt ha u))
  · intro l u
    have a : (inDeg f p:ℝ) = 1 - (lowerTrace f p.1:ℝ) :=
      (he.1 (after_zero_above ha u 0)).1
    rw [l] at a
    exact le_lowerTrace_of_inDeg_one ha (by simpa using a)

theorem trace_below_cut (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {c : I} (hc : c < lowerCut f) : lowerTrace f c = 0 := by
  by_contra hn
  have hp : 0 < lowerTrace f c := lt_of_le_of_ne (lowerTrace f c).2.1 (Ne.symm hn)
  have e := trace_pair hf ha h
  rw [Measure.volume_eq_prod] at e
  obtain ⟨i,hi,he⟩ := low_hit hp (Measure.ae_ae_of_ae_prod e)
  have ne : volume (Ioo c (lowerCut f)) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hc)).ne'
  obtain ⟨j,hj,hj'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae ne (ae_restrict_of_ae he)
  exact hj.2.not_ge ((lowerCut_le_upperTrace f hi.1).trans
    (hj'.1 (hi.2.trans_le (lowerTrace_mono ha hj.1.le))))

lemma len_ae {A B : Set I} (h : A ≤ᵐ[volume] B) :
    volume.real A ≤ volume.real B :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae h)

theorem trace_bracket (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ i : I, (upperTrace f i:ℝ) ≤ volume.real {c | lowerTrace f c ≤ i} ∧
      (lowerTrace f i = 0 → volume.real {c | lowerTrace f c < i} ≤ (upperTrace f i:ℝ)) := by
  have e := trace_pair hf ha h
  rw [Measure.volume_eq_prod] at e
  filter_upwards [Measure.ae_ae_of_ae_prod e] with i hi
  constructor
  · have u : Iio (upperTrace f i) ≤ᵐ[volume] {c | lowerTrace f c ≤ i} := by
      filter_upwards [hi] with c hc
      exact fun he => le_of_not_gt fun h' => (show c < upperTrace f i from he).not_ge (hc.1 h')
    have q := len_ae u
    rw [measureReal_def volume (Iio _),unitInterval.volume_Iio,
      ENNReal.toReal_ofReal (upperTrace f i).2.1] at q
    exact q
  · intro hl
    have u : {c | lowerTrace f c < i} ≤ᵐ[volume] Iic (upperTrace f i) := by
      filter_upwards [hi] with c hc
      exact fun he => le_of_not_gt fun h' => (show lowerTrace f c < i from he).not_ge (hc.2 hl h')
    have q := len_ae u
    rw [measureReal_def volume (Iic _),unitInterval.volume_Iic,
      ENNReal.toReal_ofReal (upperTrace f i).2.1] at q
    exact q

#print axioms trace_below_cut
#print axioms trace_bracket
end Colouring.Continuum
