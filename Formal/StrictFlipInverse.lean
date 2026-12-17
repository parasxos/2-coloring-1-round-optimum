module

public import StrictFlipZero

@[expose] public section


/-!
Z02. Exact inversion on the support of the two weights. The converse
may fail when the corresponding zero section has length zero.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

theorem band_inverse (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ s : I, (outBand f 0 s ≠ 0 → inBand f 1 s = inverseD f s) ∧
      (inBand f 0 s ≠ 0 → outBand f 1 s = inverseN f s) := by
  have a := (full_implies_zero hf h).and (after_response h hf)
  have w : MeasurePreserving Prod.swap (volume : Measure (I × I)) volume :=
    Measure.measurePreserving_swap
  have b := w.quasiMeasurePreserving.ae a
  have c := (full_implies_zero hf h).and (prior_response h hf)
  rw [Measure.volume_eq_prod] at b c
  filter_upwards [Measure.ae_ae_of_ae_prod b, Measure.ae_ae_of_ae_prod c] with s hb hc
  constructor
  · intro hn
    have ne : volume {l : I | (outDeg f (s,l):ℝ) = 0} ≠ 0 :=
      fun he => hn ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he)
    apply measureReal_congr
    filter_upwards [hb] with i hi
    refine ⟨hi.1.1,fun hd => ?_⟩
    have u := mass_zero_ae (u:=fun l => f (i,s,l)) hd
    obtain ⟨z,hz,hz',hz''⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae ne (ae_restrict_of_ae (hi.2.and u))
    have vn : ¬ (inDeg f (i,s):ℝ) + outDeg f (s,z) < 1 := fun e => by
      have t := hz'.mpr e
      exact Bool.false_ne_true (hz''.symm.trans t)
    change (outDeg f (s,z):ℝ) = 0 at hz
    change (inDeg f (i,s):ℝ) = 1
    linarith only [hz,vn,(inDeg f (i,s)).2.2]
  · intro hn
    have ne : volume {l : I | (inDeg f (l,s):ℝ) = 0} ≠ 0 :=
      fun he => hn ((measureReal_eq_zero_iff (measure_ne_top _ _)).mpr he)
    apply measureReal_congr
    filter_upwards [hc] with i hi
    refine ⟨hi.1.2,fun hd => ?_⟩
    have u := mass_zero_ae (u:=fun l => f (l,s,i)) hd
    obtain ⟨z,hz,hz',hz''⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae ne (ae_restrict_of_ae (hi.2.and u))
    have vn : ¬ (inDeg f (z,s):ℝ) + outDeg f (s,i) < 1 := fun e => by
      have t := hz'.mpr e
      exact Bool.false_ne_true (hz''.symm.trans t)
    change (inDeg f (z,s):ℝ) = 0 at hz
    change (outDeg f (s,i):ℝ) = 1
    linarith only [hz,vn,(outDeg f (s,i)).2.2]

theorem flip_increase_inverse (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    mean (flipTies f) - mean f =
      (∫ s, inverseD f s * outBand f 0 s) + (∫ s, inBand f 0 s * inverseN f s) := by
  rw [flip_increase hf ha h]
  congr 1
  · apply integral_congr_ae
    filter_upwards [band_inverse hf h] with s hs
    by_cases hz : outBand f 0 s = 0
    · simp [hz]
    · rw [hs.1 hz]
  · apply integral_congr_ae
    filter_upwards [band_inverse hf h] with s hs
    by_cases hz : inBand f 0 s = 0
    · simp [hz]
    · rw [hs.2 hz]

#print axioms flip_increase_inverse
end Colouring.Continuum
