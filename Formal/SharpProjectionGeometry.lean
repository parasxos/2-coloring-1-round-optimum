module

public import SharpProjectionWidth

@[expose] public section


/-! P05 and P06. The clipped width inequality supplies an actual
rank strictly to the right of b below the inverse edge. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule}

lemma projection_witness (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    ∃ z : I, bCut f < (z:ℝ) ∧ z < lowerCut f ∧ (upperTrace f z:ℝ) + t f < 1 := by
  have he : bCut f*u f < X f := by
    rw [X_clip h,s_id h]
    linarith only [mul_lt_mul_of_pos_right (projection_width h hn hu hv) (upos h)]
  have hw : ∃ x ∈ core f, bCut f < A f x := by
    by_contra! h'
    have hh := setIntegral_mono_on (int_unit (mA f) (A_box f)).integrableOn
      (integrable_const (bCut f)) (show MeasurableSet (core f) from measurableSet_Ioo) h'
    rw [setIntegral_const,smul_eq_mul,core_length h,mul_comm] at hh
    exact he.not_ge hh
  obtain ⟨x,hx,hx'⟩ := hw
  obtain ⟨z,hz,hz',_⟩ := regular_between (bCut_box f).1 hx' (A_box f x).2
    (show ∀ᵐ _ : I, True from Eventually.of_forall fun _ => trivial)
  have hl : (upperTrace f z:ℝ) < 1-t f :=
    (le_of_lt_inverseTrace h.alt (x:=x) (z:=z) hz').trans_lt hx.2
  exact ⟨z,hz,hz'.trans_le (core_bounds h hx).1,by linarith only [hl]⟩

theorem projection_endpoints (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    upperCut f = plateauCut f ∧ upperCut (flipOuter f) = plateauCut (flipOuter f) := by
  obtain ⟨z,hz,hz',hl⟩ := projection_witness h hn hu hv
  have he : t f < 1-plateauCut f := by
    have hh := projection_rank h.meas h.alt h.min hn (x:=z) ((min_le_right _ _).trans_lt hz)
    linarith only [hh,hl]
  exact projection_closed h.meas h.alt h.min hn he hz hz'.le hl

#print axioms projection_endpoints
end Colouring.Continuum
