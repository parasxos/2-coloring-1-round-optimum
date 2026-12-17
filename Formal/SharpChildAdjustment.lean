module

public import SharpChildFlat
public import SharpChildAxes

@[expose] public section


/-! W12 and W18. The Euler inequality pays for the strip spacing
adjustment in the actual quadratic coefficient. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}

def adjustment (N z h e:ℝ) :=
  (N-1)*z^2/2+e*(2*e-z)*(N-1)^2/(2*((N-1-z)/2-h))-2*(N-1)*e*(z-e)
def coeff (N z h e K X:ℝ) := 24*Cubic.Q N z e-1+h*(h+z)-K*X+adjustment N z h e

namespace Given
variable (d:Given N z h e κ H i j A B)
include d
lemma adjustment_bound : adjustment N z h e ≤ 2.2*z^2 := by
  have v := d.inputs.choose_spec
  have hh : 1.3<(N-1-z)/2-h := by linarith only [d.Nlo,d.capH,d.midpoint]
  have h₀ : e*(2*e-z)≤0.48*z^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr d.short)
      (show 0≤2*e+0.6*z by linarith only [v.ep,d.zp])]
  have h₁ : (N-1)^2≤2.94^2 := pow_le_pow_left₀ (by linarith only [d.Nlo])
    (by linarith only [v.hi]) 2
  have h₂ : e*(2*e-z)*(N-1)^2/(2*((N-1-z)/2-h))≤0.48*z^2*2.94^2/2.6 :=
    div_le_div₀ (by positivity) (mul_le_mul h₀ h₁ (sq_nonneg _) (by positivity))
      (by norm_num) (by linarith only [hh])
  have h₃ := v.charge d.short (show 0.16≤0.8*((1:ℝ)-0.8) by norm_num)
  unfold adjustment
  norm_num at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right v.hi (sq_nonneg z),
    mul_le_mul (show 2.9≤N-1 by linarith only [d.Nlo]) h₃ (by positivity)
      (by linarith only [d.Nlo]),sq_nonneg z]

lemma coeff_bound (K X:ℝ) : coeff N z h e K X + K*X < 1.5*H+H^2 := by
  have hh : h*(h+z)≤H^2 := by rw [d.midpoint];linarith only [sq_nonneg z]
  unfold coeff
  linarith only [hh,d.price_floor,d.adjustment_bound,mul_le_mul_of_nonneg_left d.narrow.le d.zp.le,
    mul_le_mul_of_nonneg_left d.Nlo.le d.zp.le,d.zp]

lemma scaled_coeff {U:ℝ} (hu:0<U) (K X:ℝ) :
    U^2*coeff N z h e (K/U) (X/U) + K*X < 1.5*(H*U)*U+(H*U)^2 := by
  have hh := mul_lt_mul_of_pos_left (d.coeff_bound (K/U) (X/U)) (sq_pos_of_pos hu)
  field_simp at hh
  linarith only [hh]

#print axioms scaled_coeff
end Given
end Colouring.Continuum.Residual.Localize
