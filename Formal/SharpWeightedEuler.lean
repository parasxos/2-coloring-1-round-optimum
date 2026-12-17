module

public import SharpWeightedData

@[expose] public section


/-! W08. The Euler inequality localizes the parent length,
then bounds the signed displacement from the center. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

lemma price_floor :
    4*Cubic.Q N z e-1/6-H/4+z*((N-3)/16-0.016)-0.212*z^2 ≤ 0 := by
  have v := a.inputs.choose_spec
  have hp := a.price
  unfold Euler.exactPrice at hp
  dsimp only at hp
  have h₀ : 0 ≤ 4*N-2*h-z-1 := by linarith only [v.lo,a.cap,a.small]
  have h₁ : 0 ≤ 0.016+h^2/4-h/8 := by
    linarith only [sq_nonneg (h-1/4)]
  have h₂ : 0 ≤ 3*h/16+N/16-7/32-9/64+0.212 := by
    linarith only [a.hp,v.lo]
  linarith only [hp,a.midpoint,v.tangent (by linarith only [a.cap]),
    mul_nonneg h₀ (sq_nonneg (e-3*z/4)),mul_nonneg a.cp.le a.ga,
    mul_nonneg a.cp.le (sq_nonneg (j+h+z-(1+h)/2-z)),mul_nonneg h₁ a.zp.le,
    mul_nonneg h₂ (sq_nonneg z),pow_nonneg a.hp.le 3,pow_nonneg a.zp.le 3]

lemma price_charge :
    0.103803+h^3/3+z*(0.23+h^2-h/2)-0.399*z^2+(1/24+9/16)*z^3+
      4*(h+z)*(A+(1/2-H/2+z/4-j)^2) < H := by
  have hw := a.inputs.choose_spec.sharp_shift (j+h+z) a.cap (by linarith only [a.small])
  rw [←a.price] at hw
  unfold Support.δ Cubic.Q₀ at hw
  rw [a.midpoint]
  linarith only [hw,mul_nonneg (show 0≤3*h/4+3.92/4-7/8-9/16+0.399 by linarith only [a.tall])
    (sq_nonneg z)]

lemma estimate :
    0.103803+h^3/3+0.15*z+4*(h+z)*(A+(1/2-H/2+z/4-j)^2) < H := by
  have hw : 0.15 ≤ 0.23+h^2-h/2-0.399*z := by
    linarith only [mul_nonneg (sub_nonneg.mpr a.cap)
      (show 0 ≤ 0.375-h by linarith only [a.cap]),a.small]
  linarith only [a.price_charge,mul_le_mul_of_nonneg_right hw a.zp.le,pow_nonneg a.zp.le 3]

lemma approx :
    0.10395+0.15*z+4*(h+z)*(A+(1/2-H/2+z/4-j)^2) < H := by
  linarith only [a.estimate,pow_le_pow_left₀ (by norm_num) a.tall.le 3]

lemma coarse : 0.10395+0.15*z < H := by
  linarith only [a.approx,mul_nonneg a.cp.le (add_nonneg a.ga (sq_nonneg (1/2-H/2+z/4-j)))]

lemma sharpen (hh:h≤0.093) :
    0.10395+0.1648*z+4*(h+z)*(A+(1/2-H/2+z/4-j)^2) < H := by
  have hw : 0.1648 ≤ 0.23+h^2-h/2-0.399*z+(1/24+9/16)*z^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 0.407-h by linarith only [hh]),mul_nonneg (sub_nonneg.mpr a.small.le)
        (show 0≤0.399-(1/24+9/16)*(z+0.077) by linarith only [a.small])]
  linarith only [a.price_charge,mul_le_mul_of_nonneg_right hw a.zp.le,
    pow_le_pow_left₀ (by norm_num) a.tall.le 3]

lemma deviation : (e-z/2)^2≤0.0231^2 := pow_le_pow_left₀
  (by linarith only [a.inputs.choose_spec.e_floor,a.zp]) (by linarith only [a.short,a.small]) 2

lemma Nlo : 3.90<N := by
  have v := a.inputs.choose_spec
  have hs := a.price_floor
  unfold Cubic.Q at hs
  have hz := pow_le_pow_left₀ a.zp.le a.small.le 2
  by_contra! h
  have hd := mul_le_mul h a.deviation (sq_nonneg _) (by norm_num)
  rcases le_total N 3.26 with hn|hn
  · have hh : (N-3)^2 ≤ 0.62^2 := by
      linarith only [mul_nonneg (show 0≤3.62-N by linarith only [hn]) (sub_nonneg.mpr v.lo)]
    linarith only [hs,hz,hd,a.capH,a.small,mul_le_mul hn hh (sq_nonneg _) (by norm_num),
      mul_nonneg a.zp.le (sub_nonneg.mpr v.lo)]
  have hh := pow_le_pow_left₀ (show 0≤N-3 by linarith only [hn])
    (show N-3≤0.9 by linarith only [h]) 2
  linarith only [hs,hz,hd,a.capH,mul_le_mul h hh (sq_nonneg _) (by norm_num),
    mul_nonneg a.zp.le (show 0≤(N-3)/16-0.016 by linarith only [hn])]

#print axioms Nlo
#print axioms sharpen
end Given
end Colouring.Continuum.Residual.Localize
