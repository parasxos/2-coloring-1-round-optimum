module

public import StrictBottomCut

@[expose] public section

/-!
Z03. Apply the weak response of the flipped model at original ones.
The opposite trace is bounded using a rank strictly above its cut.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma flip_response (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ s : I, ∀ᵐ i : I, ∀ᵐ z : I, f (z,i,s) = true →
      (inDeg f (z,i):ℝ) ≤ upperTrace f s := by
  let g := flipTies f
  have hg := flip_meas hf
  have opt : Optimal 0 g := by
    intro w hw
    have e := h.1 w hw.nullMeasurable
    simp only [point,tilt,g,zero_mul,flip_score hf ha h] at e ⊢
    exact e
  have le : ∀ᵐ x : T, f x = true → g x = true :=
    (flip_bits hf ha h).mono fun _ e hf => e.mpr (Or.inl hf)
  have w : MeasurePreserving Prod.swap (volume : Measure ((I × I) × I)) volume :=
    Measure.measurePreserving_swap
  have a := w.quasiMeasurePreserving.ae le
  rw [Measure.volume_eq_prod] at a
  have hi : ∀ᵐ p : I × I, (inDeg f p:ℝ) ≤ inDeg g p := by
    filter_upwards [Measure.ae_ae_of_ae_prod a] with p hp
    exact len_ae (A:={l | f (l,p) = true}) (B:={l | g (l,p) = true}) hp
  have u : MeasurePreserving (fun p : T => (p.1,p.2.1)) volume volume :=
    measurePreserving_fst.comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)
  have e : ∀ᵐ x : T, f x = true → (inDeg f (x.1,x.2.1):ℝ) ≤ upperTrace f x.2.2 := by
    filter_upwards [u.quasiMeasurePreserving.ae hi,le,weak_response hg opt] with x hx he hw
    intro ht
    have d : 1 - (upperTrace f x.2.2:ℝ) ≤ outDeg g x.2 := by
      have sub : Ioi (upperTrace f x.2.2) ⊆ {y | g (x.2.1,x.2.2,y) = true} := by
        intro y hy
        have h₁ : incident f (x.2.1,x.2.2,y) ≤ 1 := by
          unfold incident
          rw [after_zero_above ha hy,add_zero]
          exact (mass _).2.2
        exact ite_eq_left h₁
      have q := measureReal_mono (μ:=volume) sub
      rw [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f x.2.2).2.2)] at q
      exact q
    have e₁ : (inDeg f (x.1,x.2.1):ℝ) ≤ inDeg g (x.1,x.2.1) := hx
    have e₂ : (inDeg g (x.1,x.2.1):ℝ) + outDeg g x.2 ≤ 1-0/2 := hw.1 (he ht)
    linarith only [e₁,e₂,d]
  have r := reverse_outer.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at r
  filter_upwards [Measure.ae_ae_of_ae_prod r] with s h'
  rw [Measure.volume_eq_prod] at h'
  exact Measure.ae_ae_of_ae_prod h'

private lemma rank_above {i z b : I} (ha : Alternating f) (hi : 0 < i)
    (hz : z < lowerTrace (flipOuter f) b) :
    1 - (b:ℝ) ≤ (inDeg f (z,i):ℝ) := by
  have u : z < threshold f (b,i) :=
    hz.trans_le (iInf_le_of_le i (iInf_le_of_le hi le_rfl))
  have sub : Ioi b ⊆ {w | f (w,z,i) = true} :=
    fun w hw => Bool.le_iff_imp.mp (ha (le_of_lt hw) le_rfl le_rfl) (bit_of_lt ha u)
  have q := measureReal_mono (μ:=volume) sub
  rw [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr b.2.2)] at q
  exact q

theorem exterior_trace (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {s : I} (hs : lowerCut f < s) :
    1 - (lowerCut (flipOuter f):ℝ) ≤ (upperTrace f s:ℝ) := by
  by_contra! h'
  let b₀ : I := ⟨1-(upperTrace f s:ℝ),sub_nonneg.mpr (upperTrace f s).2.2,
    sub_le_self _ (upperTrace f s).2.1⟩
  have e : lowerCut (flipOuter f) < b₀ := show (_:ℝ) < 1-(upperTrace f s:ℝ) by linarith
  obtain ⟨b,hb,hb'⟩ := exists_between e
  have hm : volume (Ioo (lowerCut f) s) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs)).ne'
  obtain ⟨j,hj,hj'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_restrict_of_ae (flip_response hf ha h))
  obtain ⟨i,hi,hi'⟩ := low_hit (trace_above_cut hf ha h hj.1) hj'
  have low := trace_above_cut (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h) hb
  obtain ⟨z,hz,hz'⟩ := low_hit low hi'
  have u : i < threshold f (z,j) :=
    hi.2.trans_le (iInf_le_of_le z (iInf_le_of_le hz.1 le_rfl))
  have q := (rank_above ha hi.1 hz.2).trans (hz' (bit_of_lt ha u))
  have r : 1 - (b:ℝ) ≤ (upperTrace f s:ℝ) := q.trans (upperTrace_mono ha hj.2.le)
  change (b:ℝ) < 1-(upperTrace f s:ℝ) at hb'
  linarith only [r,hb']

#print axioms exterior_trace
end Colouring.Continuum
