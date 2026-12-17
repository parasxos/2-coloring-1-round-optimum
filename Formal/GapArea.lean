module

public import SharpKernelSquare

@[expose] public section


/-! A01. An area bound from completing the upper square.
Here w is the midpoint, not the subsequent crossing. -/
noncomputable section
namespace Colouring.SmallGap

structure Frame (q t u w v B A b : ℝ) : Prop where
  middle : w = (q+t)/2
  length : u = 1-q-t
  unequal : t < q
  close : q-t ≤ 0.003
  low : 0.29 < w
  high : w < 0.373
  vl : 0.37230 < v
  vh : v < 0.37269
  bpos : 0 < b
  cap : b < 0.608*q-0.392*t
  Ap : 0 ≤ A
  Bp : 0 ≤ B
  small : A < 0.046*q*u
  total : v^2*(1-2*v) ≤ u*(t+b)*(q-b) -
    (t+b)*(q-b)*A/q - (q-b-A/u)*B

namespace Frame
variable {q t u w v B A b : ℝ} (h : Frame q t u w v B A b)
include h
lemma wp : 0 < w := lt_trans (by norm_num) h.low
lemma qp : 0 < q := by linarith only [h.unequal,h.middle,h.low]
lemma up : 0.254 < u := by linarith only [h.middle,h.length,h.high]
lemma u0 : 0 < u := lt_trans (by norm_num) h.up
lemma ratio : 0.9948*q ≤ w := by linarith only [h.close,h.middle,h.low]
lemma length_eq : u = 1-2*w := by linarith only [h.middle,h.length]
lemma product : 0.094 ≤ w*u := by
  rw [h.length_eq]
  linarith only [h.high,mul_nonneg (sub_nonneg.mpr h.low.le) (sub_nonneg.mpr h.high.le)]

lemma costs :
    0.737*w*(A+B) ≤ w^2*u-v^2*(1-2*v) := by
  have ha : 0.737*w*q ≤ (t+b)*(q-b) := by
    have hl : -0.216*w ≤ b-(q-t)/2 := by linarith only [h.low,h.close,h.bpos]
    have hu : b-(q-t)/2 ≤ 0.216*w := by linarith only [h.middle,h.cap]
    have hp := mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)
    rw [h.middle] at hp ⊢
    have hr := mul_le_mul_of_nonneg_right h.ratio h.wp.le
    have h₀ := sq_nonneg w
    rw [h.middle] at hr h₀
    linarith only [hp,hr,h₀]
  have hb : 0.737*w ≤ q-b-A/u := by
    have hi := (div_lt_iff₀ h.u0).mpr h.small
    linarith only [hi,h.cap,h.middle,h.ratio,h.wp]
  have he : u*(t+b)*(q-b) ≤ w^2*u := by
    rw [h.middle]
    linarith only [mul_nonneg h.u0.le (sq_nonneg (q-t-2*b))]
  have hh : 0.737*w*A ≤ (t+b)*(q-b)*A/q := by
    rw [le_div_iff₀ h.qp]
    linarith only [mul_le_mul_of_nonneg_right ha h.Ap]
  linarith only [hh,he,h.total,mul_le_mul_of_nonneg_right hb h.Bp]

lemma below : w ≤ v := by
  by_contra! e
  have hp := mul_pos (sub_pos.mpr e) (show 0 < 2*(w^2+w*v+v^2)-w-v by
    nlinarith only [h.vl,e,sq_nonneg (w-v),sq_nonneg (w+v-0.744)])
  have he := h.costs
  rw [h.length_eq] at he
  linarith only [hp,he,mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.737)
    h.wp.le) (add_nonneg h.Ap h.Bp)]

lemma base :
    w^2*u-v^2*(1-2*v) ≤ w*(0.23614*(v-w)-2.68*(v-w)^2) := by
  have he : 2.68*w ≤ 2*w+1-2*v := by linarith only [h.vh,h.high]
  have hp := mul_le_mul_of_nonneg_right he (sq_nonneg (v-w))
  have hl := mul_le_mul_of_nonneg_right (show 6*v-2 ≤ 0.23614 by linarith only [h.vh])
    (mul_nonneg h.wp.le (sub_nonneg.mpr h.below))
  rw [h.length_eq]
  linarith only [hp,hl]

lemma crude : A+B ≤ 0.324*(v-w) := by
  apply le_of_mul_le_mul_left _ (mul_pos (by norm_num : (0:ℝ) < 0.737) h.wp)
  linarith only [h.costs,h.base,mul_nonneg h.wp.le (sq_nonneg (v-w)),
    mul_nonneg h.wp.le (sub_nonneg.mpr h.below)]

#print axioms crude
end Frame
end Colouring.SmallGap
