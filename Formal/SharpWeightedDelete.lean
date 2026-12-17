module

public import SharpWeightedEuler

@[expose] public section


/-! W08. The deletion cost bounds the product of the two remaining
widths. The stronger coefficient uses simultaneous control of Q and κ. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

lemma span : 1.3234 < (N-1-z)/2-h := by
  linarith only [a.Nlo,a.capH,a.midpoint]

lemma pin : |e-3*z/4| ≤ 0.213*z^2 := by
  have hs := a.spacing
  rw [abs_mul,abs_of_pos (show 0<(N-1-z)/2-h by linarith only [a.span])] at hs
  linarith only [hs,mul_le_mul_of_nonneg_right a.span.le (abs_nonneg (e-3*z/4)),sq_nonneg z]

lemma e_bounds : 0.7335*z≤e ∧ e≤0.7665*z := by
  obtain ⟨hl,hu⟩ := abs_le.mp a.pin
  have hw := mul_le_mul_of_nonneg_left a.small.le a.zp.le
  constructor <;> linarith only [hw,hl,hu,a.zp]

lemma payment : 0.178*z^2 ≤ e*(z-e) ∧ e*(z-e) ≤ 0.196*z^2 := by
  obtain ⟨hl,hu⟩ := a.e_bounds
  constructor
  · exact a.inputs.choose_spec.charge hu (by norm_num)
  linarith only [sq_nonneg z,mul_nonneg (sub_nonneg.mpr hl)
    (show 0≤e-0.2665*z by linarith only [hl,a.zp])]

lemma shapeA : H^2-i*j*(1-2*H-i-j)+i*A ≤ 0.072*z^2 := by
  have he : H^2 = h*(h+z)+z^2/4 := by rw [a.midpoint];ring
  linarith only [he,a.payment.1,a.shellA]

lemma shapeB : H^2-i*j*(1-2*H-i-j)+j*B ≤ 0.072*z^2 := by
  have he : H^2 = h*(h+z)+z^2/4 := by rw [a.midpoint];ring
  linarith only [he,a.payment.1,a.shellB]

lemma shape : H^2-i*j*(1-2*H-i-j) ≤ 0.072*z^2 := by
  linarith only [a.shapeA,mul_nonneg a.ip.le a.ga]

lemma kappa : κ≤0.03545 := by
  apply le_of_mul_le_mul_right _ (pow_pos (show 0<N by linarith only [a.Nlo]) 3)
  rw [a.inputs.choose_spec.kappa]
  have hp := sub_nonneg.mpr a.Nlo.le
  linarith only [sq_nonneg (e-z/2),hp,sq_nonneg (N-3.90),pow_nonneg hp 3]

lemma reduced : Cubic.Q₀ ≤ revenue N z h e 0.03539 i j := by
  have v := a.inputs.choose_spec
  have hw := a.deletion
  have hm := v.floor
  rcases le_total 3.92 N with hn|hn
  · have hk : κ ≤ 0.03539 := by
      apply le_of_mul_le_mul_right _ (pow_pos (show 0<N by linarith only [hn]) 3)
      rw [v.kappa]
      have hp := sub_nonneg.mpr hn
      linarith only [sq_nonneg (e-z/2),hp,sq_nonneg (N-3.92),pow_nonneg hp 3]
    unfold revenue at hw ⊢
    linarith only [hm,hw,mul_le_mul_of_nonneg_right hk (show 0 ≤ (1-z)^4 from by positivity)]
  have he : Cubic.Q₀ + 0.0003 ≤ Cubic.Q N z e := by
    have hh := pow_le_pow_left₀ (show 0≤N-3 by linarith only [a.Nlo])
      (show N-3≤0.92 by linarith only [hn]) 2
    unfold Cubic.Q Cubic.Q₀
    linarith only [mul_le_mul hn hh (sq_nonneg _) (by norm_num),
      mul_le_mul hn a.deviation (sq_nonneg _) (by norm_num)]
  have hp : (1-z)^4≤1 := (pow_le_one₀ (by linarith only [a.small]) (by linarith only [a.zp]))
  unfold revenue at hw ⊢
  linarith only [he,hw,hp,mul_le_mul_of_nonneg_right a.kappa (show 0 ≤ (1-z)^4 from by positivity)]

lemma product :
    0.0020639+0.017695*z+0.062*z^2 <
      (h+z)^2*(i*j+(2/3)*(h+z)-z/2) := by
  have hw := a.reduced
  unfold revenue Cubic.Q₀ at hw
  dsimp only at hw
  have hl := mul_nonneg (show 0≤(N-1-z)/2-h by linarith only [a.span]) (sq_nonneg (e-3*z/4))
  have hs := mul_le_mul_of_nonneg_left a.payment.2 a.cp.le
  have h₀ : (-((N-1-z)/2-h)/16-(h+z/2)/4+0.196*(h+z)+3*0.03539/4) ≤ -0.062+0.098*z := by
    linarith only [a.Nlo,a.capH,a.midpoint]
  have h₁ := mul_le_mul_of_nonneg_right h₀ (sq_nonneg z)
  have h₂ := mul_le_mul_of_nonneg_right a.small.le (pow_nonneg a.zp.le 3)
  linarith only [hw,hl,hs,h₁,h₂,pow_nonneg a.zp.le 3]

#print axioms product
end Given
end Colouring.Continuum.Residual.Localize
