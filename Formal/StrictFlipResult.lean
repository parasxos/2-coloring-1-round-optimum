module

public import StrictFlipTrace

@[expose] public section

/-!
Z02 in trace notation. Inverse formulas that are sensitive to atoms
are only asserted almost everywhere.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

theorem flip_threshold (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, (threshold (flipTies f) p:ℝ) =
      max (threshold f p:ℝ) (max (inverseTrace f p.2) (inverseTrace (flipOuter f) p.1)) := by
  have a : ∀ᵐ p : I × I, inverseD f p.2 = inverseTrace f p.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae (inverseD_ae ha)
  have b : ∀ᵐ p : I × I, inverseN f p.1 = inverseTrace (flipOuter f) p.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (inverseD_ae (flipOuter_alt ha))
  filter_upwards [a,b,flip_envelope hf ha h] with p ha' hb he
  rw [he,ha',hb]

theorem flip_mean_traces (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    mean (flipTies f) - mean f =
      (∫ s, (lowerTrace f s:ℝ)*(1-(upperTrace f s:ℝ))) +
      (∫ s, (lowerTrace (flipOuter f) s:ℝ)*(1-(upperTrace (flipOuter f) s:ℝ))) := by
  rw [flip_increase hf ha h]
  congr 1
  · apply integral_congr_ae
    filter_upwards with s
    rw [inBand_one ha,outBand_zero ha]
  · apply integral_congr_ae
    filter_upwards with s
    rw [← inBand_one (flipOuter_alt ha),← outBand_zero (flipOuter_alt ha),mul_comm]
    rfl

theorem flip_mean_inverses (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    mean (flipTies f) - mean f =
      (∫ s, inverseTrace f s*(1-(upperTrace f s:ℝ))) +
      (∫ s, inverseTrace (flipOuter f) s*(1-(upperTrace (flipOuter f) s:ℝ))) := by
  rw [flip_increase_inverse hf ha h]
  congr 1
  · apply integral_congr_ae
    filter_upwards [inverseD_ae ha] with s hs
    rw [hs,outBand_zero ha]
  · apply integral_congr_ae
    filter_upwards [inverseD_ae (flipOuter_alt ha)] with s hs
    rw [← hs,← outBand_zero (flipOuter_alt ha),mul_comm]
    rfl

theorem trace_zero_degree (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, ((outDeg f p:ℝ) = 0 →
      (inDeg f p:ℝ) = 1-(lowerTrace f p.1:ℝ) ∧ 0 < (inDeg f p:ℝ)) ∧
      ((inDeg f p:ℝ) = 0 →
      (outDeg f p:ℝ) = 1-(lowerTrace (flipOuter f) p.2:ℝ) ∧ 0 < (outDeg f p:ℝ)) := by
  filter_upwards [zero_degree hf h] with p e
  rw [← inBand_one ha,← inBand_one (flipOuter_alt ha)]
  exact e

#print axioms flip_threshold
#print axioms flip_mean_traces
#print axioms flip_mean_inverses
#print axioms trace_zero_degree
end Colouring.Continuum
