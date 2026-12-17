module

public import TreeProjectionBudget

@[expose] public section


/-! The two errors in the estimate of X draw on the same budget.
This keeps the terminal interval nonempty even for small t/q. -/

noncomputable section
namespace Colouring.Sharp.BandData

variable {q t u a b A B e X κ : ℝ} (h : BandData q t u a b A B e X κ)
include h

theorem full : funds q t u b A B < 0.046 - 3.816*(eps q t b)^2 := by
  convert h.joint le_rfl h.mass_bound using 1
  norm_num

theorem small : funds q t u b A B < 0.046 := by
  linarith only [h.full,sq_nonneg (eps q t b)]

theorem charge_id : q*u*funds q t u b A B = A+q*u*(0.88*B/(u*(t+b))) := by
  unfold funds
  rw [mul_add,mul_div_cancel₀ _ (mul_pos h.qp h.up).ne']

theorem Bcap : B ≤ 0.046*u*(t+b)/0.88 := by
  have hh := h.small
  unfold funds at hh
  have ha := div_nonneg h.Ap (mul_pos h.qp h.up).le
  have hb : 0.88*B/(u*(t+b)) ≤ 0.046 := by linarith only [hh,ha]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.88)]
  linarith only [(div_le_iff₀ (mul_pos h.up (add_pos h.tp h.bpo))).mp hb]

theorem edge_loss :
    e ≤ q-t+2.59*q*(0.88*B/(u*(t+b))) := by
  have he : u*(t+b) ≤ 2.59*q*0.88*(a-t) := by
    have hh := mul_le_mul_of_nonneg_left h.order.le h.up.le
    have hb := mul_le_mul_of_nonneg_left h.bq.le h.up.le
    linarith only [hh,hb,mul_le_mul_of_nonneg_right h.acap.le h.qp.le,mul_pos h.qp h.up]
  apply h.edge.trans
  apply add_le_add_right
  rw [← mul_div_assoc,div_le_div_iff₀ (sub_pos.mpr h.apo) (mul_pos h.up (add_pos h.tp h.bpo))]
  linarith only [mul_le_mul_of_nonneg_right he h.Bp]

theorem Xcharge : (X-q)*t ≤ q*u*funds q t u b A B := by
  let y := 0.88*B/(u*(t+b))
  have hy : 0 ≤ y := div_nonneg (mul_nonneg (by norm_num) h.Bp) (mul_pos h.up (add_pos h.tp h.bpo)).le
  have h₀ : A+q*u*y < q*u*0.046 := by
    rw [← h.charge_id]
    exact mul_lt_mul_of_pos_left h.small (mul_pos h.qp h.up)
  have he : e ≤ q-t+2.59*q*y := h.edge_loss
  have h₁ : 2.59*A < u*(q-e) := by
    linarith only [h₀,mul_le_mul_of_nonneg_left he h.up.le,
      mul_lt_mul_of_pos_right h.ratio h.up,mul_pos h.qp h.up]
  have h₂ : 0 < q-e :=
    pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg (by norm_num) h.Ap) h₁) h.up.le
  have h₃ : 2.59*(X-q) ≤ u := by
    apply le_of_mul_le_mul_right _ h₂
    linarith only [h.xcap,h₁]
  rw [h.charge_id]
  change _ ≤ A+q*u*y
  linarith only [h.xcap,mul_le_mul_of_nonneg_right he (sub_nonneg.mpr h.lower),
    mul_le_mul_of_nonneg_right h₃ (mul_nonneg h.qp.le hy)]

theorem Xbound : (X-q)*t ≤ 0.046*q*u := by
  linarith only [h.Xcharge,mul_lt_mul_of_pos_left h.small (mul_pos h.qp h.up)]

theorem Xweak : X-q ≤ 6.25*u*funds q t u b A B := by
  apply le_of_mul_le_mul_left _ h.qp
  linarith only [h.Xcharge,mul_le_mul_of_nonneg_right h.ratio.le (sub_nonneg.mpr h.lower)]

theorem Xsmall : X-q ≤ 0.2875*u := by
  linarith only [h.Xweak,mul_le_mul_of_nonneg_left h.small.le h.up.le]

theorem Xhigh : X < 1-t := by linarith only [h.Xsmall,h.up,h.sum]

private theorem ratio_term :
    b-t ≤ (0.225+eps q t b)*(q+t) := by
  have hh : eps q t b * (q+t) = b-(q-t)/2 := div_mul_cancel₀ _ (add_pos h.qp h.tp).ne'
  linarith only [hh,h.ratio,h.qp]

private theorem Xfinal {d W : ℝ}
    (hW : q+t ≤ W*u) (hd : funds q t u b A B < d-3.816*(eps q t b)^2)
    (hc : 0.225*W+6.25*d+W^2/(4*6.25*3.816) < 0.94) :
    X < 1-b-0.06*u := by
  have hl : 0 ≤ 0.225+eps q t b := by linarith only [(abs_lt.mp h.eps_bound).1]
  have he := h.ratio_term.trans (mul_le_mul_of_nonneg_left hW hl)
  have hm := mul_lt_mul_of_pos_right hd h.up
  have hh : W*eps q t b-6.25*3.816*(eps q t b)^2 ≤ W^2/(4*6.25*3.816) := by
    norm_num
    linarith only [sq_nonneg (2*6.25*3.816*eps q t b-W)]
  linarith only [he,hm,h.Xweak,h.sum,mul_le_mul_of_nonneg_right hh h.up.le,
    mul_lt_mul_of_pos_right hc h.up]

theorem Xgap : X < 1-b-0.06*u := by
  rcases lt_or_ge u 0.28 with hl|hl
  · apply h.Xfinal (W := 2.94) (d := 0.026)
    · linarith only [h.high,h.room]
    · convert h.joint (by norm_num : (0.954:ℝ) ≤ 0.974) (h.mass_sharp hl) using 1
      norm_num
    norm_num
  apply h.Xfinal (W := 2.572) _ h.full
  · norm_num
  linarith only [h.sum,hl]

theorem lower_length : 0.67*t < t-B/(u-(X-q)) := by
  have hp : 0 < u-(X-q) := by linarith only [h.Xsmall,h.up]
  have he : b ≤ 3.41*t := by linarith only [h.ratio,h.bcap,h.tp]
  rw [lt_sub_comm,div_lt_iff₀ hp]
  have hb : 0.88*B ≤ 0.046*u*(t+b) := by
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 0.88)).mp h.Bcap
  linarith only [hb,mul_le_mul_of_nonneg_right he h.up.le,
    mul_le_mul_of_nonneg_right h.Xsmall h.tp.le,mul_pos h.tp h.up]

end Colouring.Sharp.BandData
