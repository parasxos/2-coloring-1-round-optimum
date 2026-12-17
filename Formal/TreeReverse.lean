module

public import TreeReverseLayer

@[expose] public section


/-! P01. Clipped fractions and a strict bound on their sum. The
middle product and the overflow are both controlled by that sum. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau

variable {f : Rule}

def r₀ (f : Rule) := T₀ f/(t f*u f)
def s₀ (f : Rule) := (area f-overflow f)/(q f*u f)
def z₀ (f : Rule) := r₀ f+s₀ f

theorem r_pos (h : Selected f) : 0 ≤ r₀ f :=
  div_nonneg (clipped_nonneg h).2 (mul_pos (tpos h) (upos h)).le
theorem s_pos (h : Selected f) : 0 ≤ s₀ f :=
  div_nonneg (clipped_nonneg h).1 (mul_pos (qpos h) (upos h)).le
theorem z_pos (h : Selected f) : 0 ≤ z₀ f := add_nonneg (r_pos h) (s_pos h)
theorem r_id (h : Selected f) : T₀ f = t f*u f*r₀ f :=
  (mul_div_cancel₀ _ (mul_pos (tpos h) (upos h)).ne').symm
theorem s_id (h : Selected f) : area f-overflow f = q f*u f*s₀ f :=
  (mul_div_cancel₀ _ (mul_pos (qpos h) (upos h)).ne').symm

theorem z_identity (h : Selected f) :
    X f+q f*Y f/t f-q f*u f = q f*u f*(1-z₀ f) := by
  rw [X_clip h,Y_clip h,r_id h,s_id h,z₀]
  field_simp [(tpos h).ne']
  ring

theorem value_lower (h : Selected f) : 0.954*scale f < j f + H f := by
  obtain ⟨k,hk,_⟩ := binary_root
  have hh : 0.03536 < j f+H f := hk.base_lower.trans_le (attained h hk)
  have he : 1-u f = q f+t f := by unfold u; ring
  have hc := h.cuts.2.1
  rw [he] at hc
  unfold scale
  linarith only [hh,hc,mul_nonneg (upos h).le (sq_nonneg (q f-t f))]

theorem j_product (h : Selected f) : j f ≤ scale f*(1-z₀ f/2)^2 := by
  have hp := covariance h
  rw [X_clip h,Y_clip h,r_id h,s_id h] at hp
  apply le_of_mul_le_mul_left _ (upos h)
  have hh := mul_nonneg (mul_nonneg (spos h).le (upos h).le) (sq_nonneg (r₀ f-s₀ f))
  unfold scale at hh ⊢
  unfold z₀
  linarith only [hp,hh]

theorem overflow_product (h : Selected f) :
    overflow f ≤ q f*t f*(z₀ f)^2/4 := by
  have hp : overflow f * (u f)^2 ≤ (area f-overflow f)*T₀ f := clipped_overflow h
  rw [r_id h,s_id h] at hp
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos (upos h))
  have hh := mul_nonneg (mul_nonneg (spos h).le (upos h).le) (sq_nonneg (r₀ f-s₀ f))
  unfold scale at hh
  unfold z₀
  linarith only [hp,hh]

theorem z_bound (h : Selected f) : z₀ f < 0.62 := by
  have hj : H f ≤ j f := h.localization.2.2.2.2.2.2
  obtain ⟨_,_,_,_,hs,_,h₀⟩ := ZPlateau.shape h
  have h₁ : 0.69 < s f := by
    by_contra! e
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs e 2) (spos h).le
    linarith only [value_lower h,hj,hh,h₀,spos h]
  have h₂ := am_gm h
  rw [X_clip h,Y_clip h,r_id h,s_id h] at h₂
  apply lt_of_mul_lt_mul_left _ (spos h).le
  have hh := mul_lt_mul_of_pos_left h₁ (spos h)
  unfold scale at hh h₂ ⊢
  unfold z₀
  linarith only [hh,h₂]

theorem overflow_small (h : Selected f) :
    (q f+t f)*overflow f < 0.283*scale f := by
  have hl : q f+t f < 2.94*u f := by
    linarith only [h.cuts.2.2.1,h.cuts.2.2.2.2.2]
  have hn := mul_le_mul_of_nonneg_right hl.le (overflow_pos f)
  have hh := mul_le_mul_of_nonneg_left (overflow_product h) (show 0 ≤ 2.94*u f from
    mul_nonneg (by norm_num) (upos h).le)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (z_pos h) (z_bound h).le 2) (spos h).le
  have hp := spos h
  unfold scale at he hp ⊢
  linarith only [hn,hh,he,hp]

#print axioms z_identity
#print axioms j_product
#print axioms z_bound
#print axioms overflow_small

end Colouring.Continuum.Intermediate
