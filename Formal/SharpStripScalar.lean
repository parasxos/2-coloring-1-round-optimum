module

public import SharpStripChord

@[expose] public section


/-! A08. Use the same row factor on every nonnegative source of excess.
The gain on the modified columns is retained in both exterior bounds. -/

namespace Colouring.Continuum.Strip
noncomputable section

def extra (a D e : ℝ) := e*D*max (D-e) 0/(a*(a+e))

namespace Frame
variable {a u D r v e p w T d I₀ O K : ℝ} (h : Frame a u D r v)
include h

theorem credit (he : 0 ≤ e) {E : ℝ}
    (h₁ : E ≤ (a+e)*T) (h₂ : E ≤ D*max (D-e) 0/a*d) :
    E-a*T ≤ extra a D e*d := by
  have hp := h.ap
  rw [extra,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div,le_div_iff₀ hp] at h₂
  linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg a),mul_le_mul_of_nonneg_left h₂ he]

theorem refund (he : 0 ≤ e) (heu : e ≤ u) :
    D*e/(a+e)+extra a D e ≤ D*u/(u+a) := by
  have hp := h.ap
  have hl := h.up
  have hx : e*max (D-e) 0*(u+a) ≤ a^2*(u-e) := by
    rcases le_total D e with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'),mul_zero,zero_mul]
      exact mul_nonneg (sq_nonneg a) (sub_nonneg.mpr heu)
    rw [max_eq_left (sub_nonneg.mpr h')]
    linarith only [h.quarter,mul_le_mul_of_nonneg_left h' (sq_nonneg a),
      mul_nonneg (sq_nonneg (D-2*e)) (add_nonneg hl.le hp.le)]
  unfold extra
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hx h.dp.le]

theorem absorb (he : 0 ≤ e) (hed : e ≤ D) :
    extra a D e ≤ D^3/(4*a^2) := by
  have hp := h.ap
  rw [extra,max_eq_left (sub_nonneg.mpr hed),div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg a) h.dp.le) (sq_nonneg (D-2*e)),
    mul_nonneg (mul_nonneg (pow_nonneg h.dp.le 3) hp.le) he]

private theorem left (hp : 0 ≤ p) (hpu : p < u) (hw : 0 ≤ w) (hwu : w ≤ u) :
    w*slope (u+a) u p+p*slope (u+a) u w+(r+v)+extra a D (u-p) <
      u-v-D*(u-p)/(a+(u-p)) := by
  have hh : u^2/(u+a)+D*u/(u+a)+0.016 < u := by
    rw [← add_div,← lt_sub_iff_add_lt,div_lt_iff₀ (add_pos h.up h.ap)]
    linarith only [h.left_margin]
  linarith only [hh,two_chords h.up h.u₂ hp hpu.le hw hwu,h.eps,
    h.refund (sub_nonneg.mpr hpu.le) (sub_le_self _ hp)]

private theorem right (hp : u-D ≤ p) (hpu : p < u) (hw : u < w) (hwu : w ≤ u+0.06) :
    w*slope (u+a) u p+p*slope (u+a) u w+(r+v)+extra a D (u-p) <
      u-v-D*(u-p)/(a+(u-p)) := by
  have he := sub_pos.mpr hpu
  have hed : u-p ≤ D := by linarith only [hp]
  have hr : (u-p)/(a+(u-p)) ≤ D/(a+D) := by
    rw [div_le_div_iff₀ (add_pos h.ap he) (add_pos h.ap h.dp)]
    linarith only [mul_le_mul_of_nonneg_left hed h.ap.le]
  have hm : (u+0.06+D)*(D/(a+D))+(u*a-D^2-0.06*D)/(a+D)=u := by
    rw [← mul_div_assoc,← add_div,div_eq_iff (add_pos h.ap h.dp).ne']
    ring
  rw [slope_zero hw.le,slope,max_eq_left he.le,show u+a-p = a+(u-p) by ring,
    div_eq_mul_inv (D*(u-p)),mul_assoc D,← div_eq_mul_inv]
  linarith only [h.right_margin,hm,h.absorb he.le hed,h.eps,
    mul_le_mul (add_le_add_left hwu D) hr (div_nonneg he.le (add_pos h.ap he).le)
      (by have := h.dp; have := h.up; positivity)]

theorem obstruction (hp : 0 ≤ p) (hpu : p < u) (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hs : a*T < I₀+K-O)
    (hi : I₀ ≤ w*slope (u+a) u p*d)
    (ho : (u-v-D*(u-p)/(a+(u-p)))*d ≤ O)
    (hk : K ≤ p*slope (u+a) u w*d+(r+v)*d+(u+a-p)*T)
    (hk' : K ≤ p*slope (u+a) u w*d+(r+v)*d+D*max (D-(u-p)) 0/a*d) :
    u<w ∧ (p<u-D ∨ u+0.06<w) := by
  have hb := h.credit (T:=T) (d:=d) (E:=K-p*slope (u+a) u w*d-(r+v)*d)
    (sub_nonneg.mpr hpu.le) (by linarith only [hk]) (by linarith only [hk'])
  have ht : u-v-D*(u-p)/(a+(u-p)) < w*slope (u+a) u p+p*slope (u+a) u w+(r+v)+extra a D (u-p) :=
    lt_of_mul_lt_mul_right (by linarith only [hb,hs,hi,ho]) hd
  have hw' : u<w := lt_of_not_ge fun hu => (h.left hp hpu hw hu).not_ge ht.le
  exact ⟨hw',or_iff_not_imp_left.mpr fun h' => lt_of_not_ge fun hh =>
    (h.right (le_of_not_gt h') hpu hw' hh).not_ge ht.le⟩

#print axioms obstruction
end Frame
end
end Colouring.Continuum.Strip
