module

public import SharpStripFrame

@[expose] public section


/-! A08. Chords on the residual interval, with the half-size
condition u ≤ 2a replacing a square-root comparison. -/

namespace Colouring.Continuum.Strip
noncomputable section

def slope (L u p : ℝ) := max (u-p) 0/(L-p)

variable {a u D r v p w : ℝ}

theorem slope_zero {L : ℝ} (h : u ≤ p) : slope L u p = 0 := by
  rw [slope,max_eq_right (sub_nonpos.mpr h),zero_div]

theorem slope_nonneg {L : ℝ} (h : p ≤ L) : 0 ≤ slope L u p :=
  div_nonneg (le_max_right _ _) (sub_nonneg.mpr h)

theorem chord {L c : ℝ} (hu : u ≤ L) (hp : p ≤ c) (hc : c ≤ L) :
    u-c ≤ slope L u p*(L-c) := by
  by_cases h : c < u
  · rw [slope,div_mul_eq_mul_div,le_div_iff₀ (sub_pos.mpr (hp.trans_lt (h.trans_le hu))),
      max_eq_left (sub_nonneg.mpr (hp.trans h.le))]
    linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hp)]
  exact (sub_nonpos.mpr (le_of_not_gt h)).trans
    (mul_nonneg (slope_nonneg (hp.trans hc)) (sub_nonneg.mpr hc))

private lemma chord_poly {x y : ℝ} (hu : 0<u) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hx' : x ≤ u) (hy' : y ≤ u) :
    0 ≤ u^2*(u-x-y)+x*y*(6*(x+y)-2*u) := by
  rcases le_total u (x+y) with h|h
  · linarith only [mul_nonneg hu.le (mul_nonneg (sub_nonneg.mpr hx') (sub_nonneg.mpr hy')),
      mul_nonneg (mul_nonneg hx hy) (show 0 ≤ 6*(x+y)-3*u by linarith)]
  rcases le_total u (3*(x+y)) with h'|h'
  · exact add_nonneg (mul_nonneg (sq_nonneg u) (by linarith))
      (mul_nonneg (mul_nonneg hx hy) (by linarith))
  linarith only [mul_nonneg (sq_nonneg u) (show 0 ≤ u-3*(x+y) by linarith),
    mul_nonneg (mul_nonneg hu.le hx) (sub_nonneg.mpr hy'),
    mul_nonneg (sq_nonneg u) hy,mul_nonneg (mul_nonneg hx hy) (add_nonneg hx hy)]

private theorem scaled_chord (hu : 0<u) (hp : 0 ≤ p) (hp' : p ≤ u)
    (hw : 0 ≤ w) (hw' : w ≤ u) :
    w*(3*(u-p)/(u+2*(u-p)))+p*(3*(u-w)/(u+2*(u-w))) ≤ u := by
  have hh : 0 < u+2*(u-p) := by linarith
  have hi : 0 < u+2*(u-w) := by linarith
  rw [← mul_div_assoc,← mul_div_assoc,div_add_div _ _ hh.ne' hi.ne',
    div_le_iff₀ (mul_pos hh hi)]
  linarith only [chord_poly hu (sub_nonneg.mpr hp') (sub_nonneg.mpr hw')
    (sub_le_self _ hp) (sub_le_self _ hw)]

private theorem reduce_chord (hu : 0<u) (ha : u ≤ 2*a) (hp : 0 ≤ p) (hp' : p ≤ u) :
    slope (u+a) u p*(u+a) ≤ 3*(u-p)/(u+2*(u-p))*u := by
  have hh : 0 < u+2*(u-p) := by linarith
  have hi : 0 < u+a-p := by linarith
  rw [slope,max_eq_left (sub_nonneg.mpr hp'),div_mul_eq_mul_div,div_mul_eq_mul_div,
    div_le_div_iff₀ hi hh]
  linarith only [mul_nonneg (sub_nonneg.mpr hp') (mul_nonneg hp (sub_nonneg.mpr ha))]

theorem two_chords (hu : 0<u) (ha : u ≤ 2*a) (hp : 0 ≤ p) (hp' : p ≤ u)
    (hw : 0 ≤ w) (hw' : w ≤ u) :
    w*slope (u+a) u p+p*slope (u+a) u w ≤ u^2/(u+a) := by
  rw [le_div_iff₀ (show 0<u+a by linarith)]
  linarith only [mul_le_mul_of_nonneg_left (reduce_chord hu ha hp hp') hw,
    mul_le_mul_of_nonneg_left (reduce_chord hu ha hw hw') hp,
    mul_le_mul_of_nonneg_right (scaled_chord hu hp hp' hw hw') hu.le]

#print axioms two_chords
end
end Colouring.Continuum.Strip
