module

public import StrictBottom

@[expose] public section

/-! Z03. Equality at the cut itself is unnecessary. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

theorem trace_above_cut (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {c : I} (hc : lowerCut f < c) : 0 < lowerTrace f c := by
  by_contra! h'
  obtain ⟨x,hx⟩ := iInf_lt_iff.mp hc
  obtain ⟨hx',he⟩ := iInf_lt_iff.mp hx
  have hc' : 0 < c := lt_of_le_of_lt (lowerCut f).2.1 hc
  obtain ⟨i,hi,hu⟩ := low_hit (lt_min hc' hx') (trace_bracket hf ha h)
  obtain ⟨hic,hix⟩ := lt_min_iff.mp hi.2
  have l : lowerTrace f i = 0 := le_antisymm ((lowerTrace_mono ha hic.le).trans h')
    (lowerTrace f i).2.1
  have sub : Iic c ⊆ {y | lowerTrace f y < i} :=
    fun _ hy => lt_of_le_of_lt ((lowerTrace_mono ha hy).trans h') hi.1
  have u := (measureReal_mono sub).trans (hu.2 l)
  rw [measureReal_def volume (Iic _),unitInterval.volume_Iic,ENNReal.toReal_ofReal c.2.1] at u
  exact he.not_ge (le_trans (show c ≤ upperTrace f i from u) (upperTrace_mono ha hix.le))

theorem bottom_cut_length (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    volume.real {c | lowerTrace f c = 0} = (lowerCut f:ℝ) := by
  have e : {c | lowerTrace f c = 0} =ᵐ[volume] Iio (lowerCut f) := by
    filter_upwards [volume.ae_ne (lowerCut f)] with c hc
    refine ⟨?_,fun u => trace_below_cut hf ha h u⟩
    intro hl
    exact lt_of_le_of_ne (α := I) (le_of_not_gt (fun u => (trace_above_cut hf ha h u).ne' hl)) hc
  rw [measureReal_congr e,measureReal_def,unitInterval.volume_Iio,
    ENNReal.toReal_ofReal (lowerCut f).2.1]

theorem bottom_inverse (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ i, lowerTrace f i = 0 →
      (upperTrace f i:ℝ) = volume.real {c | lowerTrace f c < i} ∧
      (upperTrace f i:ℝ) = volume.real {c | lowerTrace f c ≤ i} := by
  have e : ∀ᵐ p : I × I, lowerTrace f p.1 ≠ p.2 := by
    have m : MeasurableSet {p : I × I | lowerTrace f p.1 ≠ p.2} :=
      (measurableSet_eq_fun ((lowerTrace_mono ha).measurable.comp measurable_fst) measurable_snd).compl
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae m]
    exact Eventually.of_forall fun x => (volume.ae_ne _).mono fun _ he => he.symm
  have w : MeasurePreserving Prod.swap (volume : Measure (I × I)) volume :=
    Measure.measurePreserving_swap
  have a := w.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at a
  filter_upwards [Measure.ae_ae_of_ae_prod a,trace_bracket hf ha h] with i hi hu
  intro hl
  have eq : {c | lowerTrace f c < i} =ᵐ[volume] {c | lowerTrace f c ≤ i} :=
    hi.mono fun c he => show lowerTrace f c < i ↔ lowerTrace f c ≤ i from ⟨fun h => h.le,fun h => lt_of_le_of_ne h he⟩
  have q := measureReal_congr eq
  exact ⟨le_antisymm (hu.1.trans_eq q.symm) (hu.2 hl),le_antisymm hu.1 (q.symm.trans_le (hu.2 hl))⟩

#print axioms bottom_cut_length
#print axioms bottom_inverse
end Colouring.Continuum
