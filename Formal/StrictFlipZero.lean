module

public import StrictFlipEnvelope

@[expose] public section

/-!
Z02. Exact degree identities on the zero loci, before taking traces.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

theorem after_response (h : Minimal 0 f) (hf : Measurable f) :
    ∀ᵐ p : I × I, ∀ᵐ l : I, f (p.1,p.2,l) = true ↔
      (inDeg f p:ℝ) + outDeg f (p.2,l) < 1 := by
  have e := strict_response hf h
  norm_num at e
  have w : MeasurePreserving (fun x : (I × I) × I => (x.1.1,x.1.2,x.2)) volume volume :=
    volume_preserving_prodAssoc
  have a := w.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at a
  exact Measure.ae_ae_of_ae_prod a

private theorem mass_zero_of_false {u : I → Bool} (h : ∀ᵐ l, u l ≠ true) :
    (mass u:ℝ) = 0 := by
  apply (measureReal_eq_zero_iff (measure_ne_top volume {l | u l = true})).mpr
  rw [ae_iff] at h
  simpa using h

theorem full_implies_zero (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, ((inDeg f p:ℝ) = 1 → (outDeg f p:ℝ) = 0) ∧
      ((outDeg f p:ℝ) = 1 → (inDeg f p:ℝ) = 0) := by
  filter_upwards [prior_response h hf,after_response h hf] with p hp ha
  constructor
  · intro hn
    apply mass_zero_of_false
    filter_upwards [ha] with l hl
    intro he
    linarith only [hn,hl.mp he,(outDeg f (p.2,l)).2.1]
  · intro hd
    apply mass_zero_of_false
    filter_upwards [hp] with l hl
    intro he
    linarith only [hd,hl.mp he,(inDeg f (l,p.1)).2.1]

theorem zero_degree (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, ((outDeg f p:ℝ) = 0 →
      (inDeg f p:ℝ) = 1-inBand f 1 p.1 ∧ 0 < (inDeg f p:ℝ)) ∧
      ((inDeg f p:ℝ) = 0 →
      (outDeg f p:ℝ) = 1-outBand f 1 p.2 ∧ 0 < (outDeg f p:ℝ)) := by
  filter_upwards [prior_response h hf,after_response h hf,no_double_zero hf h] with p hp ha hn
  constructor
  · intro hd
    refine ⟨?_,lt_of_le_of_ne (inDeg f p).2.1 (fun e => hn e.symm hd)⟩
    have hu : MeasurableSet {l : I | (inDeg f (l,p.1):ℝ) = 1} :=
      measurableSet_eq_fun
        ((inDeg_meas hf).subtype_val.comp (measurable_id.prodMk measurable_const)) measurable_const
    have e : {l : I | f (l,p) = true} =ᵐ[volume] {l : I | (inDeg f (l,p.1):ℝ) = 1}ᶜ := by
      filter_upwards [hp] with l hl
      rw [hd,add_zero] at hl
      exact hl.trans (lt_iff_le_and_ne.trans (and_iff_right (inDeg f (l,p.1)).2.2))
    change volume.real {l : I | f (l,p) = true} = 1 - inBand f 1 p.1
    unfold inBand
    rw [measureReal_congr e,measureReal_compl hu,probReal_univ]
  · intro hi
    refine ⟨?_,lt_of_le_of_ne (outDeg f p).2.1 (hn hi).symm⟩
    have hu : MeasurableSet {l : I | (outDeg f (p.2,l):ℝ) = 1} :=
      measurableSet_eq_fun
        ((outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id)) measurable_const
    have e : {l : I | f (p.1,p.2,l) = true} =ᵐ[volume] {l : I | (outDeg f (p.2,l):ℝ) = 1}ᶜ := by
      filter_upwards [ha] with l hl
      rw [hi,zero_add] at hl
      exact hl.trans (lt_iff_le_and_ne.trans (and_iff_right (outDeg f (p.2,l)).2.2))
    change volume.real {l : I | f (p.1,p.2,l) = true} = 1 - outBand f 1 p.2
    unfold outBand
    rw [measureReal_congr e,measureReal_compl hu,probReal_univ]

#print axioms full_implies_zero
#print axioms zero_degree
end Colouring.Continuum
