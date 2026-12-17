module

public import Mathlib

@[expose] public section


/-! A08. Uniform bounds before opening any shell. The endpoint mass
test is applied at the original strip, irrespective of how many
strips there are in the current prefix. -/

namespace Colouring.Continuum.Strip

private theorem mass_mono {t b t' b' : ℝ} (ht : 0 ≤ t) (hb : 0 ≤ b) (h : t ≤ t')
    (h' : b ≤ b') (hd : 0 ≤ 3-4*t'-8*b') :
    (t+b)*(3-4*b+2*b^2) ≤ (t'+b')*(3-4*b'+2*b'^2) := by
  have hp : 0 ≤ 3-4*b+2*b^2 := by linarith only [sq_nonneg (b-1)]
  have he : 0 ≤ 3-4*t'-4*(b+b')+2*t'*(b+b')+2*(b^2+b*b'+b'^2) := by
    linarith only [hd,h',mul_nonneg (ht.trans h) (add_nonneg hb (hb.trans h')),
      sq_nonneg b,sq_nonneg b',mul_nonneg hb (hb.trans h')]
  linarith only [mul_nonneg (sub_nonneg.mpr h) hp,mul_nonneg (sub_nonneg.mpr h') he]

theorem mass_window {t b l : ℝ} (ht : 0 < t) (hb : 0 < b)
    (hm : 1 ≤ (t+b)*(3-4*b+2*b^2)) (h : b < 0.258*t)
    (hl : l < 0.303*t) (hn : l=b ∨ 2*b ≤ l) : 0.293<t ∧ 0.214<t-l := by
  have h₁ : 0.293<t := by
    by_contra! h'
    have hh := mass_mono (b':=0.258*0.293) ht.le hb.le h' (by linarith) (by norm_num)
    linarith only [hm,hh]
  refine ⟨h₁,?_⟩
  rcases hn with rfl|hn
  · linarith only [h,h₁]
  have h₂ : 0.308<t := by
    by_contra! h'
    have hh := mass_mono (b':=0.1515*0.308) ht.le hb.le h' (by linarith) (by norm_num)
    linarith only [hm,hh]
  linarith only [hl,h₂]

structure Frame (a u D r v : ℝ) : Prop where
  al : 0.214 < a
  ah : a < 0.373
  ul : 0.254 < u
  uh : u < 0.42
  dp : 0 < D
  dh : D < 0.16
  rp : 0 ≤ r
  vp : 0 ≤ v
  small : r+v < 0.008
  half : v < D/2

namespace Frame
variable {a u D r v : ℝ} (h : Frame a u D r v)
include h

theorem ap : 0<a := lt_trans (by norm_num) h.al
theorem up : 0<u := lt_trans (by norm_num) h.ul
theorem ad : D<a := by linarith only [h.al,h.dh]
theorem ud : D<u := by linarith only [h.ul,h.dh]
theorem u₂ : u ≤ 2*a := by linarith only [h.al,h.uh]
theorem eps : r+2*v < 0.016 := by linarith only [h.rp,h.small]
theorem kap : 0.094<u-D := by linarith only [h.ul,h.dh]
theorem rho : r < u-D := by linarith only [h.kap,h.small,h.vp]
theorem tiny {A : ℝ} (ha : A/u < 0.022) : A/0.06 < u-D := by
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<0.06)]
  linarith only [h.ul,h.dh,(div_lt_iff₀ h.up).mp ha]

theorem retain : D+(u+a)*(r+v)/u < a := by
  rw [← lt_sub_iff_add_lt',div_lt_iff₀ h.up]
  have hp := mul_lt_mul_of_pos_left h.small (add_pos h.up h.ap)
  linarith only [hp,mul_lt_mul_of_pos_right h.dh h.up,
    mul_pos (sub_pos.mpr h.al) (sub_pos.mpr h.ul),h.ul,h.al,h.ah]

theorem column {c Irow A : ℝ} (hc : 0 ≤ c) (hl : c < u+a)
    (hm : (u-r-v)*(u+a-c) ≤ max (u-c) 0*(Irow+D-A)) :
    c < u ∧ u+a-D-(u+a)*(r+v)/u ≤ Irow-A ∧ u < Irow-A := by
  have hu : 0 < u-r-v := by linarith only [h.ul,h.small]
  have h₁ : c<u := by
    by_contra! hh
    rw [max_eq_right (sub_nonpos.mpr hh),zero_mul] at hm
    exact (mul_pos hu (sub_pos.mpr hl)).not_ge hm
  rw [max_eq_left (sub_nonneg.mpr h₁.le)] at hm
  have he : u+a-D-(u+a)*(r+v)/u ≤ Irow-A := by
    rw [sub_le_comm,le_div_iff₀ h.up]
    apply le_of_mul_le_mul_left _ (sub_pos.mpr h₁)
    linarith only [mul_le_mul_of_nonneg_right hm h.up.le,
      mul_nonneg (mul_nonneg hc h.ap.le) hu.le]
  exact ⟨h₁,he,by linarith only [he,h.retain]⟩

theorem quarter : D^2*(u+a) < 4*a^2*(u-D) := by
  have e : 0.0256*(u+a) < 4*a^2*(u-0.16) := by
    linarith only [h.al,h.ul,mul_pos (sub_pos.mpr h.ul) (sub_pos.mpr h.al),
      mul_nonneg (sq_nonneg (a-0.214)) (show 0 ≤ u-0.16 by linarith only [h.ul])]
  linarith only [e,mul_pos (sub_pos.mpr h.dh) (sq_pos_of_pos h.ap),
    mul_pos (sub_pos.mpr h.dh) (mul_pos (add_pos h.dp (show 0<(0.16:ℝ) by norm_num))
      (add_pos h.up h.ap))]

theorem left_margin : 0.016*(u+a) < u*(a-D) := by
  linarith only [h.al,h.ul,mul_pos h.up (sub_pos.mpr h.dh),
    mul_pos (sub_pos.mpr h.al) (sub_pos.mpr h.ul)]

theorem right_margin : 0.016 + D^3/(4*a^2) < (u*a-D^2-0.06*D)/(a+D) := by
  have hp : D^3/(4*a^2) < 0.0224 := by
    rw [div_lt_iff₀ (by have := h.ap; positivity)]
    linarith only [pow_lt_pow_left₀ h.dh h.dp.le (by decide : (3:ℕ)≠0),
      pow_lt_pow_left₀ h.al (by norm_num) (by decide : (2:ℕ)≠0)]
  rw [lt_div_iff₀ (add_pos h.ap h.dp)]
  linarith only [mul_lt_mul_of_pos_right hp (add_pos h.ap h.dp),
    pow_lt_pow_left₀ h.dh h.dp.le (by decide : (2:ℕ)≠0),
    h.al,h.dh,mul_pos (sub_pos.mpr h.ul) h.ap]

#print axioms column
#print axioms right_margin
end Frame
end Colouring.Continuum.Strip
