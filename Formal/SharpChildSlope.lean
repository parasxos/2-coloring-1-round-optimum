module

public import SharpChildPrices

@[expose] public section


/-! W13. At half the first shifted cut, an upper bound on the loss
coefficient is affine after multiplication by the first arm. Two
tangent inequalities then suffice for the entire range. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m : ℝ}

def loss (a b p f:ℝ) :=
  2+f/a+(2*(b-f)-0.206*(2*f-0.206)/(2*b))/p

lemma coeff_upper {a b p:ℝ} (ha:0<a) (hl:a≤j) (hu:j≤b) (hp:0<p)
    (hk:p≤k z f j) (hf:0<f) (hfj:f≤j)
    (ht:0≤2*(b-f)-0.206*(2*f-0.206)/(2*b)) :
    f*C z f j (f/2) ≤ k z f j*loss a b p f := by
  have hj := ha.trans_le hl
  have hb := hj.trans_le hu
  have hk' := hp.trans_le hk
  have he : K z f j=k z f j+(j-f) := by unfold K k kw;rw [max_eq_right hfj];ring
  have hh : f*C z f j (f/2) = k z f j*(2+f/j)+2*(j-f)-f^2/(2*j) := by
    rw [C,he]
    field_simp
    ring
  have hd : 0.206*(2*f-0.206)/(2*b)≤f^2/(2*j) := by
    apply le_trans (b:=f^2/(2*b))
    · exact div_le_div_of_nonneg_right (by linarith only [sq_nonneg (f-0.206)]) (by positivity)
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [hu])
  have hs : 2*(b-f)-0.206*(2*f-0.206)/(2*b) ≤
      k z f j*((2*(b-f)-0.206*(2*f-0.206)/(2*b))/p) := by
    rw [←mul_div_assoc,le_div_iff₀ hp,mul_comm]
    exact mul_le_mul_of_nonneg_right hk ht
  rw [loss,hh]
  linarith only [hs,hd,hu,mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left hf.le ha hl) hk'.le]

lemma coeff_lower (hf:0<f) (hu:f≤0.25) (hj:0.25≤j)
    (hh:0.29<K z f j) (hk:0.0879<k z f j) : 2<C z f j (f/2) := by
  have he : K z f j=k z f j+(j-f) := by
    unfold K k kw
    rw [max_eq_right (hu.trans hj)]
    ring
  have hs : 2.3<K z f j/(f/2) := (lt_div_iff₀ (by positivity)).mpr (by linarith only [hh,hu])
  have ht : -0.3<(K z f j-(j-f)-f/2)/j :=
    (lt_div_iff₀ (by linarith only [hj])).mpr (by linarith only [he,hu,hk,hj])
  unfold C
  linarith only [hs,ht]

lemma v_test (w:Shift z f j A B x m) (hu:f≤0.25) (hj:0.25≤j)
    (hh:0.29<K z f j) (hk:0.0879<k z f j) {v u:ℝ}
    (hc:f*C z f j (f/2) ≤ k z f j*v) (ha:A+0.5*B<2*u*f-u^2*v) :
    0<V z f j A B (f/2) := by
  have hp := coeff_lower w.fp hu hj hh hk
  have he : (A+0.5*B)*C z f j (f/2)< f*k z f j := by
    apply lt_of_mul_lt_mul_left _ w.fp.le
    linarith only [mul_nonneg w.kp.le (sq_nonneg (f-u*v)),
      mul_le_mul_of_nonneg_left hc (add_nonneg w.ga
        (mul_nonneg (show (0:ℝ)≤0.5 by norm_num) w.gb)),
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ha
        (pos_of_mul_pos_right ((mul_pos w.fp (show 0<C z f j (f/2) by
          linarith only [hp])).trans_le hc) w.kp.le)) w.kp]
  rw [V,delta,max_eq_right (sub_nonpos.mpr (hu.trans hj))]
  linarith only [he,mul_le_mul_of_nonneg_left hp.le w.gb]

#print axioms v_test
end Colouring.Continuum.Residual.Localize.Child

namespace Colouring.Continuum.Residual.Localize.Given
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
variable (d:Given N z h e κ H i j A B)
include d
theorem test_half (hi:i-z≤0.25) (hj:0.25≤j) (w:Shift z (i-z) j A B x m) :
    0<V z (i-z) j A B ((i-z)/2) := by
  have hh : 0.29<K z (i-z) j := by unfold K;linarith only [d.kmin]
  rcases le_total j 0.39 with h'|h'
  · have hk : 0.152≤k z (i-z) j := by
      unfold k kw
      rw [max_eq_right (hi.trans hj)]
      linarith only [d.narrow,h']
    have hv := coeff_upper (by norm_num : (0:ℝ)<0.25) hj h' (by norm_num) hk w.fp
      (hi.trans hj) (by norm_num;linarith only [hi])
    apply v_test w hi hj hh d.kw_floor (u:=0.042) hv
    unfold loss
    norm_num
    linarith only [hi,d.fmin,d.weight hi 0.5 (by norm_num) (by linarith only [hj]) d.lower_line_cap]
  have hv := coeff_upper (by norm_num : (0:ℝ)<0.39) h' d.jcap.le (by norm_num)
    d.kw_floor.le w.fp (hi.trans hj) (by norm_num;linarith only [hi])
  apply v_test w hi hj hh d.kw_floor (u:=0.028) hv
  unfold loss
  norm_num
  linarith only [hi,d.fmin,d.weight hi 0.5 (by norm_num) (by linarith only [hj]) (d.upper_line_cap h')]

#print axioms test_half
end Colouring.Continuum.Residual.Localize.Given
