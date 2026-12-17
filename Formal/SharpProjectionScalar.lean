module

public import SharpProjectionData
public import SharpProjection
public import TreeReverse
public import StrictNormalTail
public import MiddleSplit

@[expose] public section


/-! P05. Charge the oriented end against the middle inequality
before dropping the nonnegative factor. In particular no positive
mass at a jump of the upper traces is assumed. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule}

lemma projection_middle (h : Selected f) :
    H f + t f*u f*(1-z₀ f)*e f ≤ right (flipOuter f)+right f := by
  let v := q f+u f*s₀ f
  have hv : q f ≤ v := le_add_of_nonneg_right (mul_nonneg (upos h).le (s_pos h))
  have hv' : v ≤ (edge f:ℝ) := by
    have hs : s₀ f ≤ 1 := by
      have hh := z_bound h
      rw [z₀] at hh
      linarith only [hh,r_pos h]
    unfold v
    linarith only [mul_le_of_le_one_right (upos h).le hs,u_edge f]
  let c : I := ⟨v,(qpos h).le.trans hv,hv'.trans (edge f).2.2⟩
  have hc : c ∈ Icc (lowerCut f) (edge f) := ⟨hv,hv'⟩
  have he : e f ≤ b f c :=
    tailWidth_anti (flipOuter_alt h.alt) (unitInterval.symm_le_symm.mpr hc.1)
  have he' : (c:ℝ) = q f+u f*s₀ f := rfl
  have hl := middle_split h hc
  rw [X_clip h,Y_clip h,r_id h,s_id h,he',show (edge f:ℝ) = u f+q f by
    rw [u_edge]; ring] at hl
  have hz := mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_pos (tpos h) (upos h)).le (show 0 ≤ 1-z₀ f by linarith only [z_bound h]))
  unfold z₀ at *
  linarith only [hl,hz]

lemma projection_charge (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    0 < e f ∧ e f ≤ bCut f ∧
    H f ≤ e f*((aCut f-t f)*(q f-bCut f)+overflow f-t f*u f*(1-z₀ f)) := by
  have h₀ : d f = 0 := by
    have hg : upperCut f < (edge f:ℝ) := show upperCut f < 1-t f from lt_sub_comm.mp hu
    unfold d tailWidth
    rw [upper_after_cut h.alt hg,show ((1:I):ℝ) = 1 from rfl,sub_self]
  have h₁ := normal_right h.meas h.alt h.min hn (Or.inl hu.le)
  rw [h₀,zero_mul] at h₁
  have h₂ := oriented_right (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min) (flip_plateau_pos hn) hv.le hu.le
  rw [← h.overflow_control.1] at h₂
  change right (flipOuter f) ≤ e f*((aCut f-t f)*(q f-bCut f)+overflow f) at h₂
  have h₃ : (edge (flipOuter f):ℝ) < upperCut (flipOuter f) :=
    show 1 - q f < upperCut (flipOuter f) from sub_lt_comm.mp hv
  have h₄ : t f < (edge (flipOuter f):ℝ) :=
    show t f < 1-q f from sub_pos.mp (upos h)
  refine ⟨sub_pos.mpr (show (upperTrace (flipOuter f) (edge (flipOuter f)):ℝ) < 1 from
    upper_before_cut (flipOuter_alt h.alt) h₃),?_,?_⟩
  · exact projection_tail (flipOuter_meas h.meas) (flipOuter_alt h.alt)
      (flipOuter_minimal h.meas h.min) (flip_plateau_pos hn) ((min_le_left _ _).trans_lt h₄)
  · linarith only [projection_middle h,h₁,h₂]

lemma projection_product (h : Selected f) :
    j f ≤ q f*t f*u f*(1-s₀ f)*(1-r₀ f) := by
  have hh := covariance h
  rw [X_clip h,Y_clip h,r_id h,s_id h] at hh
  apply le_of_mul_le_mul_left _ (upos h)
  linarith only [hh]

lemma projection_base (h : Selected f) :
    Sharp.cutBound (t f/q f) * (q f^2*u f) ≤ j f + H f := by
  obtain ⟨k,hk,_⟩ := binary_root
  have hh : 0.03536 < j f+H f := hk.base_lower.trans_le (attained h hk)
  have he : 1-u f = q f+t f := by unfold u; ring
  have hc := h.cuts.2.1
  rw [he] at hc
  have hq := qpos h
  rw [show Sharp.cutBound (t f/q f) * (q f^2*u f) = 0.954*u f*(q f+t f)^2/4 by
    unfold Sharp.cutBound; field_simp]
  linarith only [hh,hc]

lemma projection_hyp (h : Selected f) :
    Sharp.Projection (t f/q f) (s₀ f) (r₀ f) := by
  have he := z_bound h
  unfold z₀ at he
  refine ⟨div_pos (tpos h) (qpos h),(div_le_one (qpos h)).mpr h.orient,
    s_pos h,by linarith only [he,r_pos h],r_pos h,by linarith only [he,s_pos h],?_⟩
  apply le_of_mul_le_mul_right _ (mul_pos (sq_pos_of_pos (qpos h)) (upos h))
  have eq : 2*(t f/q f)*(1-s₀ f)*(1-r₀ f)*(q f^2*u f) =
      2*(q f*t f*u f*(1-s₀ f)*(1-r₀ f)) := by
    field_simp [(qpos h).ne']
  rw [eq]
  linarith only [projection_base h,projection_product h,h.localization.2.2.2.2.2.2]

#print axioms projection_hyp
end Colouring.Continuum
