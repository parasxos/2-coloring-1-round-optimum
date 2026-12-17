module

public import Mathlib

@[expose] public section


/-! P05 and P07. Algebraic replacements of both interval covers
in alt-projections.md at f8daadb. x is the ratio t/q. -/

namespace Colouring.Sharp

noncomputable def cutBound (x : ℝ) : ℝ := 0.954*(1+x)^2/4

structure Projection (x r s : ℝ) : Prop where
  x0 : 0 < x
  x1 : x ≤ 1
  r0 : 0 ≤ r
  r1 : r ≤ 1
  s0 : 0 ≤ s
  s1 : s ≤ 1
  bottom : cutBound x ≤ 2*x*(1-r)*(1-s)

theorem Projection.ratio {x r s : ℝ} (h : Projection x r s) : 0.16 < x := by
  have hh : cutBound x ≤ 2*x := h.bottom.trans (by
    have := h.x0
    exact (mul_le_of_le_one_right (mul_nonneg (by positivity) (sub_nonneg.mpr h.r1))
      (sub_le_self _ h.s0)).trans (mul_le_of_le_one_right (by positivity) (sub_le_self _ h.r0)))
  by_contra! h'
  unfold cutBound at hh
  linarith only [hh,h',sq_nonneg (x-0.16)]

theorem Projection.width {x r s : ℝ} (h : Projection x r s) :
    r*(1+s*(x+2.94*x/(1+x))) < cutBound x := by
  let c := cutBound x
  let U := 1+4*x
  have hx := h.x0
  have hc : 0 < c := by unfold c cutBound; positivity
  have hr := h.r0
  have hs := h.s0
  have hu : c < U := by unfold c cutBound U; nlinarith [h.x1]
  have hu' : U < 5.6*c := by
    unfold c cutBound U
    linarith only [sq_nonneg (2*x-1),hx]
  have hl : 0 < 8*c*U-(U+c)^2 := by
    have hs' := mul_pos (show 0 < 2.6*c-(U-3*c) by linarith)
      (show 0 < 2.6*c+(U-3*c) by linarith)
    linarith only [hs',(pow_pos hc 2)]
  by_contra! hbad
  have he : x+2.94*x/(1+x) ≤ 4*x := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith
  have hm : c ≤ r*(1+s*(4*x)) := hbad.trans (by gcongr)
  have h1 := mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*x*(1-s) by exact mul_nonneg (by positivity) (sub_nonneg.mpr h.s1))
  have h2 := mul_le_mul_of_nonneg_left h.bottom (show 0 ≤ 1+s*(4*x) by positivity)
  unfold U at hl
  unfold c at hl h1
  unfold cutBound at hl h1 h2
  linarith only [hl,h1,h2,sq_nonneg (8*x*(1-s)-(1+4*x+0.954*(1+x)^2/4))]

private theorem discriminant {x Y : ℝ} (hx : 0 < x) (hY : 0.06 ≤ Y) (hY' : Y ≤ 1) :
    (1+x-Y)^2 < 4*cutBound x*(1-(1-x)*Y) := by
  let f := fun y : ℝ => 0.954*(1+x)^2*(1-(1-x)*y)-(1+x-y)^2
  have h0 : 0 < f 0.06 := by
    unfold f
    linarith only [mul_nonneg hx.le (sq_nonneg (x-0.5)),sq_nonneg (x-0.32),hx]
  have h1 : 0 < f 1 := by unfold f; linarith only [hx,sq_nonneg x,pow_pos hx 3]
  have h : 0 < (1-Y)*f 0.06+(Y-0.06)*f 1 := by
    rcases hY'.eq_or_lt with rfl | hh
    · linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hh) h0)
        (mul_nonneg (sub_nonneg.mpr hY) h1.le)
  unfold cutBound
  unfold f at h
  linarith only [h,mul_nonneg (sub_nonneg.mpr hY) (sub_nonneg.mpr hY')]

private theorem edge_lower {x P s : ℝ} (hx : 0.16 < x) (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hs : 0 ≤ s) (h : (1-P)*(1/2-0.735*(1+x)/x*P) ≤ s) :
    max P 0.06 ≤ P+x*(1-P)*s := by
  have hx' : 0 < x := by linarith
  have h1 := mul_nonneg (mul_nonneg hx'.le (sub_nonneg.mpr hp')) hs
  refine max_le (by linarith) ?_
  by_cases hh : 0.06 ≤ P
  · linarith
  have h2 : (1-P)*(x/2-0.735*(1+x)*P) ≤ x*s := by
    have h3 := mul_le_mul_of_nonneg_left h hx'.le
    field_simp at h3
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hp')
  have h4 : 0.075-0.735*1.15*P ≤ x/2-0.735*(1+x)*P := by
    linarith only [mul_nonneg (show 0 ≤ x-0.15 by linarith) (show 0 ≤ 1/2-0.735*P by linarith)]
  have h5 := mul_le_mul (pow_le_pow_left₀ (by norm_num) (show 0.94 ≤ 1-P by linarith) 2)
    h4 (by linarith) (sq_nonneg _)
  linarith only [hp,h3,h5]

theorem Projection.edge {x r s α P : ℝ} (h : Projection x r s)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hr : α*P ≤ r) (hr' : r ≤ α)
    (hc : cutBound x ≤ α*(1-α)*(1-P)+x*(α*(1-s)+r*(s-α))) :
    s < (1-P)*(1/2-0.735*(1+x)/x*P) := by
  have hx := h.x0
  have hx' := h.ratio
  have hx1 := h.x1
  by_contra! hbad
  rcases le_total α s with hs | hs
  · have h1 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hr' (sub_nonneg.mpr hs)) hx.le
    have h2 := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr ha')) hp
    have h3 := mul_nonneg (show 0 ≤ 1+x by positivity) (sq_nonneg (α-1/2))
    unfold cutBound at hc
    linarith only [h1,h2,h3,hc,mul_pos (show 0 < 1+x by positivity)
      (show 0 < 0.954*(1+x)-1 by linarith)]
  let Y := max P 0.06
  let B := 1-(1-x)*Y
  have hY : P ≤ Y := le_max_left _ _
  have hY' : Y ≤ 1 := max_le hp' (by norm_num)
  have hb : 0 < B := by
    unfold B
    linarith [mul_le_mul_of_nonneg_left hY' (sub_nonneg.mpr hx1)]
  have hm := edge_lower hx' hp hp' h.s0 hbad
  have hineq : cutBound x ≤ α*(1+x-Y)-B*α^2 := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hs)) hx.le
    have h2 := mul_le_mul_of_nonneg_left hm ha
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY (sub_nonneg.mpr hx1)) (sq_nonneg α)
    unfold B Y at *
    linarith only [h1,h2,h3,hc]
  have hq : (1+x-Y)^2 < 4*cutBound x*B := discriminant hx (le_max_right _ _) hY'
  linarith only [hq,mul_le_mul_of_nonneg_left hineq hb.le,sq_nonneg (2*B*α-(1+x-Y))]

end Colouring.Sharp
