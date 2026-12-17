module

public import GapCompare

@[expose] public section


/-! Common upper estimate before taking the two small-gap boxes or
eliminating the spike branch. -/
noncomputable section
namespace Colouring.SmallGap
variable {q t u w A B j : ℝ}
structure Window (q t u w A B j : ℝ) : Prop where
  low : 0.288 < t
  left : t ≤ w
  right : w ≤ q
  upper : q < 0.38
  length : u = 1-q-t
  Ap : 0 ≤ A
  Bp : 0 ≤ B
  jp : 0 ≤ j
namespace Window
variable (h : Window q t u w A B j)
include h
lemma tp : 0 < t := by linarith only [h.low]
lemma wp : 0 < w := h.tp.trans_le h.left
lemma qp : 0 < q := h.wp.trans_le h.right
lemma up : 0 < u := by linarith only [h.length,h.upper,h.right,h.left]
lemma zp : 0 ≤ w-t := sub_nonneg.mpr h.left
lemma ep : 0 ≤ q-w := sub_nonneg.mpr h.right
lemma dp : 0 ≤ q-t := sub_nonneg.mpr (h.left.trans h.right)
lemma wz : w-t ≤ q-t := sub_le_sub_right h.right _
lemma qe : w*(q-w) ≤ q*(q-t) :=
  mul_le_mul h.right (sub_le_sub_left h.left _) h.ep h.qp.le

theorem collect :
    let z := w-t
    let D := q-t
    let μ := max (1-3*t) 0
    bill q t u w A B j ≤
      (1+q/u+D/t)*A*B+(j*q^2/u+q*D/t)*z*B+μ*z*(A+w*(q-w))+
      (q^2/2+(1-2*t)^2/128+D^2)*z^2+z*(D-z)*q*t := by
  have hr : w^2 ≤ q^2 := pow_le_pow_left₀ h.wp.le h.right 2
  have h₁ : w*(A+j*w*(w-t))*B/u ≤ q/u*A*B+j*q^2/u*(w-t)*B := by
    rw [show q/u*A*B+j*q^2/u*(w-t)*B = (q*A*B+j*q^2*(w-t)*B)/u by ring,
      div_le_div_iff_of_pos_right h.up]
    linarith only [mul_le_mul_of_nonneg_right h.right (mul_nonneg h.Ap h.Bp),
      mul_le_mul_of_nonneg_right hr (mul_nonneg (mul_nonneg h.jp h.zp) h.Bp)]
  have h₂ : (w-t)*(A+w*(q-w))*(B/t) ≤ (q-t)/t*A*B+q*(q-t)/t*(w-t)*B := by
    rw [← mul_div_assoc,
      show (q-t)/t*A*B+q*(q-t)/t*(w-t)*B = ((q-t)*A*B+q*(q-t)*(w-t)*B)/t by ring,
      div_le_div_iff_of_pos_right h.tp]
    linarith only [mul_le_mul_of_nonneg_right h.wz (mul_nonneg h.Ap h.Bp),
      mul_le_mul_of_nonneg_right h.qe (mul_nonneg h.zp h.Bp)]
  have h₃ : (1-2*w)^2 ≤ (1-2*t)^2 := pow_le_pow_left₀
    (by linarith only [h.right,h.upper]) (by linarith only [h.left]) 2
  have h₄ : (w-t)^4 ≤ (q-t)^2*(w-t)^2 := by
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.zp h.wz 2) (sq_nonneg (w-t))]
  have h₅ := mul_le_mul_of_nonneg_right h.right (mul_nonneg h.zp (mul_nonneg h.ep h.tp.le))
  unfold bill
  dsimp only
  linarith only [h₁,h₂,h₄,h₅,mul_le_mul_of_nonneg_right hr (sq_nonneg (w-t)),
    mul_le_mul_of_nonneg_right h₃ (sq_nonneg (w-t))]

#print axioms collect
end Window
end Colouring.SmallGap
