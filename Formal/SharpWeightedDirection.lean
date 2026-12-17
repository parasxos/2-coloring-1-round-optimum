module

public import SharpWeightedSum

@[expose] public section


/-! W08. The lower bound on the signed cut difference uses the
actual exchange slack and the cap on the second charge. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

private lemma lower_height {β:ℝ} (hb:β=j+h+z) (hv:β≤0.435) :
    0.114-0.133*(β-0.39) < H := by
  have he := pow_le_pow_left₀ (show 0≤0.55-β by linarith only [hv])
    (show 0.55-β ≤ 1/2-H/2+z/4-j by linarith only [a.midpoint,a.zp,a.coarse,hb]) 2
  have hm := mul_le_mul a.lower.le he (sq_nonneg _) a.cp.le
  linarith only [hm,a.approx,mul_nonneg a.cp.le a.ga,a.zp,sq_nonneg (β-0.39),hv,hb,a.beta_lower]

private lemma shift {β:ℝ} (hb:β=j+h+z) (hv:β≤0.435) :
    0.058*z ≤ z*(-1/4-2*(h+z)^2+(j+h+z-1/2-2*(h+z))^2)+((N-1-z)/2-h)*(z-e) := by
  have hs := (abs_le.mp a.spacing).2
  have h₀ := pow_le_pow_left₀ (show 0≤2*(h+z) by linarith only [a.cp])
    (show 2*(h+z)≤-(j+h+z-1/2-2*(h+z)) by linarith only [hb,hv]) 2
  linarith only [hs,mul_le_mul_of_nonneg_right h₀ a.zp.le,
    mul_le_mul_of_nonneg_right a.span.le a.zp.le,mul_le_mul_of_nonneg_right a.narrow.le a.zp.le,
    mul_nonneg a.zp.le (sq_nonneg (h+z)),a.zp]

private lemma deficit {β:ℝ} (hb:β=j+h+z) (hv:β≤0.435) :
    1.1025*H-0.2025*β-0.04*z ≤ i*(1-2*H-i-j)-B := by
  have hh : 0 < 1.1025*H-0.2025*β := by linarith only [a.coarse,a.zp,hv]
  have hw : 0.09*z ≤ 0.04*j := by linarith only [a.narrow,a.beta_lower,a.upper]
  apply le_of_mul_le_mul_left _ a.jp
  have hj : β-H=j+z/2 := by linarith only [a.midpoint,hb]
  have hm : j*(1.1025*H-0.2025*β) ≤ H^2 := by
    refine le_trans (mul_le_mul_of_nonneg_right (show j≤β-H by linarith only [hj,a.zp]) hh.le) ?_
    linarith only [sq_nonneg (1.45*H-0.45*β)]
  linarith only [a.shapeB,hm,sq_nonneg z,mul_le_mul_of_nonneg_right hw a.zp.le]

lemma difference_lower : -0.045<j+z-i := by
  by_contra! h'
  let β := j+h+z
  have hv : β≤0.435 := by unfold β;linarith only [a.left.2,h']
  have hb : 0.35<β := a.beta_lower
  have hp := a.lower_height (β:=β) rfl hv
  have h₁ : β*(1.1575-2*β)+H*(2*β-2.1025) < 0 := by
    linarith only [mul_lt_mul_of_pos_right hp (show 0<2.1025-2*β by linarith only [hv]),
      sq_nonneg (β-0.3903),hv,hb]
  have he : (j+z-i)*(1-h-z-i-j)+B-A < 0.19*z := by
    have hu := a.deficit (β:=β) rfl hv
    have hw := mul_le_mul_of_nonneg_right h' (show 0≤β by linarith only [hb])
    have hm := mul_nonneg (sub_nonneg.mpr hb.le) a.zp.le
    have hs := congrArg (fun t => (2*β-1-i)*t) a.midpoint
    unfold β at *
    linarith only [h₁,hu,a.ga,hw,hm,hs,a.midpoint,congrArg (fun t => i*t) a.midpoint]
  linarith only [a.shift (β:=β) rfl hv,a.exchange,mul_lt_mul_of_pos_left he a.cp,
    mul_nonneg a.zp.le a.ga,mul_le_mul_of_nonneg_right a.upper.le a.zp.le,a.zp]

#print axioms difference_lower
end Given
end Colouring.Continuum.Residual.Localize
