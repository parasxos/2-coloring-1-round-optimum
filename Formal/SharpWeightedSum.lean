module

public import SharpWeightedWidths

@[expose] public section


/-! W08. The separate bounds combine directly after weighting each
supporting inequality by its own width. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

lemma joint : H^2-i*j*(1-2*H-i-j)-0.072*z^2+(i*A+j*B) ≤ 5*A*B := by
  have he : 0.2 < 1-i-j := by linarith only [a.sum,a.coarse,a.zp]
  have hw : H^2-h*(h+z)-e*(z-e) ≤ 0.072*z^2 := by
    rw [a.midpoint]
    linarith only [a.payment.1]
  apply le_of_mul_le_mul_left _ (show 0<1-i-j by linarith only [he])
  linarith only [a.shell,mul_le_mul_of_nonneg_right hw (show 0≤1-i-j by linarith only [he]),
    mul_le_mul_of_nonneg_right he.le (mul_nonneg a.ga a.gb)]

lemma width_sum : A+B<0.013 := by
  by_contra! h'
  let E := A+B
  let R := i*A+j*B
  have hp : 0<E := by unfold E;linarith only [h']
  have hu : E<0.022 := by unfold E;linarith only [a.first_width,a.second_width]
  have hd : 0.155*E ≤ R := by
    unfold E R
    linarith only [mul_le_mul_of_nonneg_right
      (show 0.155≤ i by linarith only [a.left_bound,a.cap]) a.ga,
      mul_le_mul_of_nonneg_right (show 0.155≤j by linarith only [a.beta_lower,a.upper]) a.gb]
  have hm : (E-0.011)*R ≤ (0.0161+5*E)*(A*B) := by
    have hc : 0≤0.6*A*(A-0.011)+0.5*A*B := by
      linarith only [mul_nonneg a.ga (sub_nonneg.mpr h'),
        mul_nonneg a.ga (sub_nonneg.mpr a.second_width.le),a.ga]
    unfold E R
    linarith only [mul_le_mul_of_nonneg_left a.first_line.le a.ga,
      mul_le_mul_of_nonneg_left a.second_line.le a.gb,mul_le_mul_of_nonneg_left a.joint hp.le,
      mul_nonneg a.cp.le hc,mul_nonneg (sub_nonneg.mpr a.upper.le) (mul_nonneg a.ga a.gb)]
  have he : (0.0161+5*E)*E<4*0.155*(E-0.011) := by
    linarith only [show 0.013≤E from h',mul_nonneg (sub_nonneg.mpr hu.le)
      (sub_nonneg.mpr (show 0.013≤E from h'))]
  have hb : 4*(A*B)≤E^2 := by unfold E;linarith only [sq_nonneg (A-B)]
  linarith only [hm,mul_le_mul_of_nonneg_left hd
    (show 0≤E-0.011 by linarith only [show 0.013≤E from h']),
    mul_le_mul_of_nonneg_left hb (show 0≤0.0161+5*E by positivity),mul_lt_mul_of_pos_right he hp]

#print axioms width_sum
end Given
end Colouring.Continuum.Residual.Localize
