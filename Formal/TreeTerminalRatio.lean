module

public import TreeProjectionEdge

@[expose] public section


/-! P10. The corrected relation at a short terminal interval is an
inequality with error t(b−ℓ)(t−ℓ). Splitting at t=1/9 avoids a
derivative estimate for the final cubic. -/

noncomputable section
namespace Colouring.Sharp.BandData

variable {q t u a b A B e X κ l : ℝ} (h : BandData q t u a b A B e X κ)
include h

private theorem peak (ht : t ≤ 0.25*q) :
    2*(q*t*u) - t^2*(1-2*t) < 0.03536 := by
  rw [h.sum]
  rcases le_total t (1/9) with hl|hl
  · have hh : 0 ≤ 1 - 4*(1/9+t)+5*(1/9^2+t/9+t^2) := by
      linarith only [hl,h.tp,sq_nonneg t]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) hh,
      mul_nonneg h.tp.le (sq_nonneg (2*q-(1-t)))]
  have he : 0 ≤ q+5*t-1 := by linarith only [ht,hl]
  have h₀ : 0 ≤ q-4*t := by linarith only [ht]
  linarith only [mul_nonneg (mul_nonneg h₀ he) h.tp.le,
    mul_nonneg (sq_nonneg (t-7/57)) (show 0 ≤ t+7/114 by linarith only [hl])]

private theorem ratio_price (ht : t ≤ 0.25*q) (hl : 0.67*t ≤ l) :
    t*(1-2*t-l) ≤ 0.84*q*(u-(X-q)) := by
  let s := 1-u
  have he : s = q+t := by unfold s; linarith only [h.sum]
  have hs : 0 < s := he.symm ▸ add_pos h.qp h.tp
  have hm : t ≤ s/5 := by linarith only [ht,he]
  have hn : 0 ≤ 1-2.67*(s/5+t) := by linarith only [h.high,he,hm]
  have h₀ := mul_nonneg (sub_nonneg.mpr hm) hn
  have h₁ : s/5*(1-2.67*(s/5)) ≤ 0.5985*(0.8*s)*u := by
    unfold s at *
    linarith only [mul_nonneg (sub_nonneg.mpr h.room.le) hs.le,hs]
  have h₂ : 0.8*s ≤ q := by linarith only [he,ht]
  linarith only [h₀,h₁,mul_le_mul_of_nonneg_right h₂ h.up.le,
    mul_le_mul_of_nonneg_right h.Xsmall h.qp.le,mul_le_mul_of_nonneg_left hl h.tp.le]

private theorem edge_price (ht : t ≤ 0.25*q) (hl : 0 ≤ l) (hb : l ≤ b) :
    t*(b-l)*(e-(q-t)) ≤ 0.37*q*B := by
  have h₀ : t ≤ 0.588*u := by linarith only [ht,h.room,h.high]
  have h₁ : b ≤ 0.546*q := by linarith only [h.bcap,h.ratio,h.qp]
  have h₂ := mul_le_mul h₀ (show b-l ≤ 0.546*q by linarith only [hl,h₁])
    (sub_nonneg.mpr hb) (mul_nonneg (by norm_num) h.up.le)
  have he : t*(b-l) ≤ 0.37*q*(a-t) := by
    linarith only [h₂,mul_le_mul_of_nonneg_right h.acap.le h.qp.le,mul_pos h.qp h.up]
  have hh : e-(q-t) ≤ B/(a-t) := by linarith only [h.edge]
  have hx := mul_le_mul_of_nonneg_left hh (mul_nonneg h.tp.le (sub_nonneg.mpr hb))
  exact hx.trans ((mul_le_mul_of_nonneg_right he
    (div_nonneg h.Bp (sub_pos.mpr h.apo).le)).trans_eq (by field_simp [(sub_pos.mpr h.apo).ne']))

theorem ratio_low (hb : l < b) (hl : 0.67*t ≤ l) (hl' : l ≤ t)
    (hB : (t-l)*(u-(X-q)) = B)
    (hc : κ + (t*b*(1-b-t)-b*B-t*(b-l)*(e-b)) ≤
      2*(q*t*u-t*A-(q-A/u)*B)) :
    0.25*q < t := by
  by_contra! ht
  have h₀ : t*l*(1-t-l)+t*u*(b-l) ≤
      t*b*(1-b-t)-t*(b-l)*(e-b)+0.37*q*B := by
    have hh := h.edge_price ht ((mul_pos (by norm_num) h.tp).le.trans hl) hb.le
    rw [h.sum]
    linarith only [hh,mul_nonneg (mul_nonneg h.tp.le (sub_nonneg.mpr hb.le)) (sub_nonneg.mpr hl')]
  have h₁ : t^2*(1-2*t) ≤ t*l*(1-t-l)+0.84*q*B := by
    rw [← hB]
    linarith only [mul_le_mul_of_nonneg_right (h.ratio_price ht hl) (sub_nonneg.mpr hl')]
  have h₂ : 2*(q-A/u) ≥ b+0.37*q+0.84*q := by
    have ha : A/u < 0.046*q := (div_lt_iff₀ h.up).mpr h.area_cap
    linarith only [ha,h.bcap,h.ratio,h.qp]
  linarith only [h₀,h₁,hc,h.kv,h.peak ht,mul_le_mul_of_nonneg_right h₂ h.Bp,
    mul_nonneg h.tp.le h.Ap,mul_nonneg (mul_nonneg h.tp.le h.up.le) (sub_nonneg.mpr hb.le)]

#print axioms ratio_low
end Colouring.Sharp.BandData
