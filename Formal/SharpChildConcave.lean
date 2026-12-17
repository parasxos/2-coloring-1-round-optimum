module

public import Mathlib

@[expose] public section


/-! W18. The two rational penalties are convex on the three affine
segments used to evaluate the discriminant. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Flat
variable {s u v x y a b H G t q p r : ℝ}

def blend (s a b:ℝ) := s*a+(1-s)*b
def slack (H t q:ℝ) := 1+2*H-q-t
def bound (H t q:ℝ) :=
  t*(1+2*H-t)-0.013-0.013*(q/slack H t q)
    -0.052*(q^2/(slack H t q-1/16))-1.5*H-H^2

lemma blend_pos (hs:0≤ s) (hu:s≤1) (ha:0<a) (hb:0<b) : 0<blend s a b := by
  unfold blend
  rcases hs.eq_or_lt with h|h
  · rw [← h,zero_mul,sub_zero,one_mul,zero_add];exact hb
  exact add_pos_of_pos_of_nonneg (mul_pos h ha) (mul_nonneg (sub_nonneg.mpr hu) hb.le)

lemma convex_ratio (hs:0≤ s) (hu:s≤1) (ha:0<a) (hb:0<b)
    (hx:0≤x) (hy:0≤y) (he:(a-b)*(x-y)≤0) :
    blend s x y/blend s a b ≤ blend s (x/a) (y/b) := by
  have hh : 0≤(a-b)*(a*y-b*x) := by
    linarith only [mul_nonneg (sq_nonneg (a-b)) hy,mul_nonpos_of_nonneg_of_nonpos hb.le he]
  have hd := blend_pos hs hu ha hb
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  unfold blend
  field_simp
  linarith only [mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hu)) hh]

lemma convex_square (hs:0≤ s) (hu:s≤1) (ha:0<a) (hb:0<b) :
    (blend s x y)^2/blend s a b ≤ blend s (x^2/a) (y^2/b) := by
  have hd := blend_pos hs hu ha hb
  rw [div_le_iff₀ hd]
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  unfold blend
  field_simp
  linarith only [mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hu)) (sq_nonneg (a*y-b*x))]

lemma chord (hs:0≤ s) (hu:s≤1) (hq:0≤q) (hr:0≤r)
    (ha:1/16<slack H t q) (hb:1/16<slack G p r)
    (hc:(slack H t q-slack G p r)*(q-r)≤0)
    (he:0<bound H t q) (hg:0<bound G p r) :
    0<bound (blend s H G) (blend s t p) (blend s q r) := by
  have hm := blend_pos hs hu he hg
  have hl := convex_ratio hs hu (lt_trans (by norm_num) ha) (lt_trans (by norm_num) hb) hq hr hc
  have hw := convex_square (x:=q) (y:=r) hs hu (sub_pos.mpr ha) (sub_pos.mpr hb)
  have heq : slack (blend s H G) (blend s t p) (blend s q r)=
      blend s (slack H t q) (slack G p r) := by unfold slack blend;ring
  have hi : blend s (slack H t q) (slack G p r)-1/16=
      blend s (slack H t q-1/16) (slack G p r-1/16) := by unfold blend;ring
  rw [bound,heq,hi]
  unfold bound at hm
  have hv := mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hu)) (sq_nonneg ((H-t)-(G-p)))
  simp only [blend] at hm hl hw ⊢
  linarith only [hm,hl,hw,hv]

#print axioms chord
end Colouring.Continuum.Residual.Localize.Flat
