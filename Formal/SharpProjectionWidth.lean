module

public import SharpProjectionScalar

@[expose] public section


/-! P05. Width bound and its geometric consequences. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule}

lemma projection_omega (h : Selected f) : overflow f ≤ q f*t f*s₀ f*r₀ f := by
  have hp : overflow f * (u f)^2 ≤ (area f-overflow f)*T₀ f := clipped_overflow h
  rw [r_id h,s_id h] at hp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (upos h))
  linarith only [hp]

lemma projection_width (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    q f*s₀ f < q f-bCut f := by
  obtain ⟨hl,hr,he⟩ := projection_charge h hn hu hv
  have h₀ := nonneg_of_mul_nonneg_right ((qt h).2.2.2.2.2.trans he) hl
  have h₁ := he.trans (mul_le_mul_of_nonneg_right (hr.trans hv.le) h₀)
  have h₂ : aCut f - t f ≤ u f :=
    sub_le_sub (sub_le_sub_left (upper_cut_ge h.meas h.alt h.min) 1) le_rfl
  have hq := qpos h
  have ht := tpos h
  have hu' := upos h
  by_contra! h'
  have h₃ := mul_le_mul_of_nonneg_left (mul_le_mul h₂ h' (sub_nonneg.mpr hv.le) hu'.le) hq.le
  have h₄ := mul_le_mul_of_nonneg_left (projection_omega h) hq.le
  have h₅ : Sharp.cutBound (t f/q f) ≤ s₀ f*(1+r₀ f*(t f/q f+t f/u f)) := by
    apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos hq) hu')
    rw [show s₀ f*(1+r₀ f*(t f/q f+t f/u f))*(q f^2*u f) =
      q f^2*u f*s₀ f + q f*t f*u f*s₀ f*r₀ f + q f^2*t f*s₀ f*r₀ f by field_simp; ring]
    unfold z₀ at h₁
    linarith only [projection_base h,projection_product h,h₁,h₃,h₄]
  have h₆ : t f/u f ≤ 2.94*(t f/q f)/(1+t f/q f) := by
    have hl : q f+t f < 2.94*u f := by
      linarith only [h.cuts.2.2.1,h.cuts.2.2.2.2.2]
    field_simp
    linarith only [hl]
  have hp := r_pos h
  have hs := s_pos h
  apply (projection_hyp h).width.not_ge
  exact h₅.trans (by gcongr)

end Colouring.Continuum
