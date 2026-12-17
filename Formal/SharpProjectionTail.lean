module

public import SharpProjectionBand

@[expose] public section


/-! P01 and P05. The tail estimate follows from the actual
plateau cut, which also yields the stronger rank comparison. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma flip_plateau_pos (hn : volume {p | threshold f p = 1} ≠ 0) :
    volume {p | threshold (flipOuter f) p = 1} ≠ 0 := by
  intro h
  have he : ∀ᵐ p, threshold (flipOuter f) p ≠ 1 := by rw [ae_iff]; simpa using h
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he' : ∀ᵐ p, threshold f p ≠ 1 := mp.quasiMeasurePreserving.ae he
  rw [ae_iff] at he'
  exact hn (by simpa using he')

lemma upperCut_lt (ha : Alternating f) (hn : volume {p | threshold f p = 1} ≠ 0) :
    upperCut f < 1 := (upper_le_plateau f).trans_lt (plateau_ne_one ha hn)

lemma projection_rank (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0) {x : I}
    (hx : min (lowerCut f:ℝ) (1-upperCut (flipOuter f)) < (x:ℝ)) :
    plateauCut f ≤ (upperTrace f x:ℝ) := by
  rcases min_lt_iff.mp hx with hx|hx
  · exact trace_lower_plateau hf ha h hx
  by_contra! h'
  have hL := upperCut_lt ha hn
  have hM := upperCut_lt (flipOuter_alt ha) (flip_plateau_pos hn)
  obtain ⟨y,hy,hy',hi⟩ := regular_between (upperTrace f x).2.1 h' (plateauCut_box f).2
    (inv_projection hf ha h hL hM)
  exact hx.not_ge ((le_inverseTrace ha (z:=x) (x:=y) hy.le).trans (hi.1 (plateau_before_cut ha hy')))

theorem projection_tail (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0) {x : I}
    (hx : min (lowerCut f:ℝ) (1-upperCut (flipOuter f)) < (x:ℝ)) :
    tailWidth f x ≤ 1 - upperCut f :=
  sub_le_sub_left ((upper_le_plateau f).trans (projection_rank hf ha h hn hx)) _

#print axioms projection_tail
end Colouring.Continuum
