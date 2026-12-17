module

public import MiddleCharge
public import TreeReverseFinal

@[expose] public section


/-! P01 and P02. The two opposite strict signs concern the widths
where the upper trace equals one. They do not refer to plateauCut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Intermediate ZPlateau
variable {f : Rule}

lemma Selected.other_tail (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (he : q f ≤ 1 - upperCut (flipOuter f) ∨ 1-upperCut f ≤ t f) :
    right (flipOuter f) ≤ e f*overflow f := by
  rw [h.overflow_control.1]
  exact normal_right (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min) (flip_plateau_pos hn) he

lemma Selected.reverse_est (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (ha : 1-upperCut f < t f) (hb : q f < 1-upperCut (flipOuter f)) :
    0 < d f ∧ H f ≤ d f*(W₀ f-d f*(u f-T₀ f/t f)) := by
  have hx : (edge f:ℝ) < upperCut f := (show 1-t f < upperCut f by linarith only [ha])
  have hd : 0 < d f := sub_pos.mpr (upper_before_cut h.alt hx)
  have he : e f = 0 := by
    have hg : upperCut (flipOuter f) < (edge (flipOuter f):ℝ) :=
      (show upperCut (flipOuter f) < 1-q f by linarith only [hb])
    unfold e d tailWidth
    rw [upper_after_cut (flipOuter_alt h.alt) hg]
    exact sub_self _
  have hl := h.other_tail hn (.inl hb.le)
  rw [he,zero_mul] at hl
  have hr := reverse_right h.meas h.alt h.min (tpos h) (upos h) ha
  have hw : d f ≤ 1-upperCut f := projection_tail h.meas h.alt h.min hn
    ((min_le_left _ _).trans_lt (show q f < (edge f:ℝ) by linarith only [u_edge f,upos h]))
  obtain ⟨c,hc,_,hm⟩ := interpolate h (show (0:ℝ) ∈ Icc (0:ℝ) 1 from ⟨le_rfl,zero_le_one⟩)
  have hc' : d f ≤ a f c := tailWidth_anti h.alt hc.2
  have hw' : 0 ≤ u f-T₀ f/t f := by
    rw [sub_nonneg,div_le_iff₀ (tpos h),r_id h]
    have hv : r₀ f ≤ 1 := by linarith only [show r₀ f+s₀ f < 0.62 from z_bound h,s_pos h]
    linarith only [mul_le_mul_of_nonneg_left hv (mul_pos (tpos h) (upos h)).le]
  have hw'' := mul_le_mul_of_nonneg_left hw (mul_nonneg hd.le hw')
  have hp := mul_le_mul_of_nonneg_left hc' (mul_nonneg (mul_pos (qpos h) (upos h)).le
    (show 0 ≤ 1-z₀ f by linarith only [z_bound h]))
  have hi : q f*u f*(1-z₀ f) = q f*(u f-T₀ f/t f)-(area f-overflow f) := by
    rw [z₀,s_id h,r_id h,mul_assoc (t f),mul_div_cancel_left₀ _ (tpos h).ne']
    ring
  rw [hi] at hm hp
  refine ⟨hd,?_⟩
  unfold W₀
  linarith only [hm,hl,hr,hw'',hp]

theorem Selected.orientation (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hd : t f < q f) :
    t f < 1-upperCut f ∧ 1-upperCut (flipOuter f) < q f := by
  by_contra hn'
  have hl := h.other_tail hn (by by_cases ha : t f < 1-upperCut f
                                 · exact .inl (le_of_not_gt fun hb => hn' ⟨ha,hb⟩)
                                 · exact .inr (le_of_not_gt ha))
  apply same_impossible h hn _ hl
  apply normal_right h.meas h.alt h.min hn
  by_contra! hh
  obtain ⟨hp,he⟩ := h.reverse_est hn hh.1 hh.2
  exact h.reverse_impossible hd hp he

#print axioms Selected.reverse_est
#print axioms Selected.orientation
end Colouring.Continuum
