module

public import GapArea

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.SmallGap.Frame
variable {q t u w v B A b : ℝ} (h : Frame q t u w v B A b)
include h

lemma square :
    0.9948*w*(A+B) ≤ w^2*u-v^2*(1-2*v) + 0.34*(A+B)^2/u := by
  let z := b-(q-t)/2
  have he : (t+b)*(q-b) = w^2-z^2 := by rw [h.middle]; unfold z; ring
  have hw : q-b = w-z := by rw [h.middle]; unfold z; ring
  have hp : (0.9948*w)*A ≤ w^2*A/q := by
    rw [le_div_iff₀ h.qp]
    linarith only [mul_le_mul_of_nonneg_right h.ratio (mul_nonneg h.wp.le h.Ap)]
  have hs : A/q ≤ 0.046*u := (div_le_iff₀ h.qp).mpr (by linarith only [h.small])
  have ht := h.total
  rw [mul_assoc u,he,hw] at ht
  have hc : z*B - z^2*(u-A/q) ≤ 0.263*B^2/u := by
    rw [le_div_iff₀ h.u0]
    linarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg (sq_nonneg z) h.u0.le),
      sq_nonneg (0.954*z*u-0.5*B),sq_nonneg B]
  have hl : A/u*B+0.263*B^2/u ≤ 0.34*(A+B)^2/u := by
    rw [div_mul_eq_mul_div,← add_div,div_le_div_iff_of_pos_right h.u0]
    linarith only [sq_nonneg (17*A-8*B),sq_nonneg B]
  rw [show (w^2-z^2)*A/q = w^2*A/q-z^2*(A/q) by ring] at ht
  linarith only [ht,hc,hp,hl,mul_nonneg h.wp.le h.Bp]

lemma improve {c : ℝ} (hb : A+B ≤ c*(v-w)) :
    0.9948*(A+B) ≤ 0.23614*(v-w)-(2.68-0.34*c^2/0.094)*(v-w)^2 := by
  have hx : 0.34*(A+B)^2/u ≤ w*(0.34*c^2/0.094)*(v-w)^2 := by
    rw [div_le_iff₀ h.u0,show 0.34*c^2/0.094 = 170/47*c^2 by ring]
    linarith only [pow_le_pow_left₀ (add_nonneg h.Ap h.Bp) hb 2,
      mul_le_mul_of_nonneg_right h.product (mul_nonneg (sq_nonneg c) (sq_nonneg (v-w)))]
  apply le_of_mul_le_mul_left _ h.wp
  linarith only [hx,h.base,h.square]

theorem area : A+B ≤ 0.2375*(v-w)-2.4*(v-w)^2 := by
  have hh : A+B ≤ 0.2375*(v-w) := by
    linarith only [h.improve h.crude,h.below,sq_nonneg (v-w)]
  linarith only [h.improve hh,h.below,sq_nonneg (v-w)]

#print axioms area
end Colouring.SmallGap.Frame
