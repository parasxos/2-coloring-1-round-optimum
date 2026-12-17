module

public import SharpJointRates

@[expose] public section


/-! W16, reversed orientation. The area carried in the Euler identity
is now the second width in oriented coordinates. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Weighted

lemma loss_reverse {A B k ξ c z f j q b:ℝ}
    (hk:0.29≤k) (hf:0.225≤f) (hc:c≤0.161) (hj:j=q-c)
    (ha:0≤A) (hb:0≤B) (hp:0<b) (hξ:ξ=b-(j-f)) (hd:ξ≤0.07)
    (hr:k*ξ≤B+((c+ξ+B/f)/j)*A) :
    (2+2*f/k)*A+1.4*B+(X q j b A k+(z+0.4*c))*B/f+(f+k)*ξ-0.89*B ≤
    ca f k*A+cb q c z f k*B+cross f k*A*B := by
  have hk':0<k := by linarith only [hk]
  have hf':0<f := by linarith only [hf]
  have hm:0<f-0.07 := by linarith only [hf]
  have h₀:j≥f-0.07 := by linarith only [hξ,hd,hp]
  have he : (c+ξ+B/f)/j ≤ (0.231+B/f)/(f-0.07) :=
    div_le_div₀ (by positivity) (by linarith only [hc,hd]) hm h₀
  have hh := hr.trans (add_le_add_right (mul_le_mul_of_nonneg_right he ha) B)
  have hw:=mul_le_mul_of_nonneg_left hh (show 0≤1+f/k by positivity)
  rw [←mul_assoc,show (1+f/k)*k=f+k by field_simp;ring] at hw
  have hx : X q j b A k+(z+0.4*c) ≤ 2*q-0.6*c+z := by
    unfold X
    linarith only [hj,hp,div_nonneg (mul_nonneg (show (0:ℝ)≤2 by norm_num) ha) hk'.le]
  have hv:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx hb) hf'.le
  unfold ca cb cross
  simp only [div_eq_mul_inv,mul_inv_rev] at hv hw ⊢
  linarith only [hv,hw]

end Colouring.Continuum.Residual.Localize.Joint

namespace Colouring.Continuum.Residual.Localize.Given
open Joint Colouring.Weighted
variable {N z h e κ H i j A B b : ℝ} (a : Given N z h e κ H i j A B)
include a

lemma reverse_extra :
    0 ≤ reverseZ N H (j+h+z) z (Joint.L N z h) e (e*(z-e)) (Joint.Z N z h e)+1.44*(0.22*z) := by
  have hv : 0.48*(1.323+3.90)-0.8 ≤ 0.48*(Joint.L N z h+N)-0.8 := by
    unfold Joint.L;linarith only [a.span,a.Nlo]
  have he:=mul_le_mul a.paid.1 hv (by norm_num) a.inputs.choose_spec.ep.le
  have hn := a.inputs.choose_spec.hi
  unfold reverseZ
  linarith only [he,a.Z_cost,mul_le_mul_of_nonneg_right hn a.zp.le,
    mul_le_mul_of_nonneg_right hn (sq_nonneg z),mul_le_mul_of_nonneg_right a.narrow.le a.zp.le,
    mul_le_mul_of_nonneg_right a.capH.le a.zp.le,mul_le_mul_of_nonneg_right a.beta_lower.le a.zp.le,
    mul_le_mul a.payment.1 (show 2.88*3.90-4.8≤2.88*N-4.8 by linarith only [a.Nlo])
      (by norm_num) (by linarith only [a.payment.1,sq_nonneg z]),a.zp,sq_nonneg z]

lemma reverse_margin :
    0.062+7.5*credit i j h H z e + 0.89*A <
      (j+h+z)*(1-(i+h))+0.4*(j+h+z)*(1-(j+h+z))+1.56*H*(j+h+z)+
      (i+h+(j+h+z))*(1-i-j)-2.6*H-3.48*H^2-0.02*(N-1)-1.44*(24*Cubic.Q N z e-1)+
      reverseZ N H (j+h+z) z (Joint.L N z h) e (e*(z-e)) (Joint.Z N z h e) := by
  have hc : 0.89≤1.44*6*(h+z) := by linarith only [a.lower]
  have ht : 0.5+H/2-(j+h+z)≤Joint.tilt H z j :=
    le_trans (by linarith only [a.midpoint,a.zp] : 0.5+H/2-(j+h+z)≤1/2-H/2+z/4-j) (le_max_left _ _)
  have he : credit i j h H z e ≤ (Joint.P (1-i-j)-H)*(H+(1-(1-i-j))/2)+0.072*z^2 := by
    have hu:=a.moving_center
    unfold Joint.loss at hu
    linarith only [hu,mul_nonneg (show 0≤1-i-j-2*H by linarith only [a.sum])
      (sq_nonneg (j+z-i-z))]
  have hh := baseline_back (q:=i+h) a.kmin.le a.joint_data.ku
    (by linarith only [a.joint_data.hl,a.zp]) a.capH.le a.beta_lower.le
    (by linarith only [a.difference_lower]) (by linarith only [a.midpoint]) ht he
    a.joint_data.wp a.zp.le a.narrow.le
  unfold back at hh
  linarith only [hh,a.reverse_extra,a.refund,mul_le_mul_of_nonneg_right hc a.ga,
    mul_le_mul_of_nonneg_right hc (sq_nonneg (Joint.tilt H z j)),a.inputs.choose_spec.hi]

set_option maxHeartbeats 800000 in
theorem reverse_pay
    (hb : 0<b) (hj:b< i-z) (hξ : b-(i-z-j)≤0.07)
    (hd : (1-i-j)*(b-(i-z-j))≤A+((j+h+z+A/j+b-(i-z))/(i-z))*B) :
    0 < Joint.X (i+h) (i-z) b B (1-i-j)+(z+0.4*(h+z)) ∧ 0 < j-A/j ∧
    Joint.value N z h e (j+h+z) (i+h) (j+h+z) b A B A <
      (Joint.X (i+h) (i-z) b B (1-i-j)+(z+0.4*(h+z)))*(j-A/j) := by
  have hx : 2*B/(1-i-j)<0.08 := (div_lt_iff₀ (by linarith only [a.kmin])).mpr
    (by linarith only [a.second_width,a.kmin])
  have hy : A/j<0.08 := (div_lt_iff₀ a.jp).mpr (by linarith only [a.first_width,a.jmin])
  refine ⟨by unfold Joint.X;linarith only [hj,hx,a.left_bound,a.cp,a.zp],
    by linarith only [hy,a.jmin],?_⟩
  have hc:=reverse_fees (q:=i+h) (d:=i-z-j) (W:=credit i j h H z e)
    a.jmin.le a.kmin.le (by linarith only [hb,hξ]) (by linarith only [a.difference_lower])
    a.upper.le a.zp.le a.narrow.le (by ring) (by ring) a.gb a.ga
    (by linarith only [a.width_sum]) (by rw [show j+(i-z-j)+z=i by ring];unfold credit;linarith only [a.shell])
  rw [show j+h+z+A/j+b-(i-z)=h+z+(b-(i-z-j))+A/j by ring] at hd
  have hw:=loss_reverse (q:=i+h) (z:=z) a.kmin.le a.jmin.le a.upper.le
    (by ring) a.gb a.ga hb rfl hξ hd
  have hv:=reverse_base (q:=i+h) (t:=j+h+z) (K:=1-i-j) (D:=i-z-j) (f:=j) (j:=i-z)
    (N:=N) (Q:=Cubic.Q N z e) (L:=Joint.L N z h) (e:=e) (S:=e*(z-e)) (Z:=Joint.Z N z h e)
    (b:=b) (A:=B) (B:=A) (G:=0) (X:=Joint.X (i+h) (i-z) b B (1-i-j)+(z+0.4*(h+z)))
    a.midpoint (by rw [a.midpoint];ring) (by ring) (by ring) (by ring) (by unfold Joint.X;ring)
  unfold Joint.value
  linarith only [hc,hw,hv,a.reverse_margin]

#print axioms reverse_pay
end Colouring.Continuum.Residual.Localize.Given
