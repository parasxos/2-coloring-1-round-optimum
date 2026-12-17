module

public import SharpCubicData

@[expose] public section


/-! R11. Concavity at fixed parent parameters and the coarse
exclusion of small parent lengths. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
variable {N z e κ h H : ℝ} {n : ℕ}

lemma B_simple (N:ℝ) : B N = (4-N*(N-3)^2)/24 := by unfold B; ring

lemma near {N:ℝ} (hn : 2.38 ≤ N) (hn' : N≤3) :
    N*(N-3)^2 ≤ 1 := by
  have he : N*(N-3)^2 ≤ 2.38*(2.38-3)^2 := by
    have hh : N^2+2.38*N+2.38^2-6*(N+2.38)+9 ≤ 0 := by
      linarith only [mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hn) (sub_nonpos.mpr hn'),hn']
    linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) hh]
  linarith only [he]

lemma far {N M:ℝ} (hn : 3≤N) (hn' : N≤M) :
    N*(N-3)^2 ≤ M*(M-3)^2 :=
  mul_le_mul hn' (pow_le_pow_left₀ (sub_nonneg.mpr hn) (sub_le_sub_right hn' 3) 2)
    (sq_nonneg _) (by linarith only [hn,hn'])

namespace Inputs
variable (a:Inputs N z e κ h n)
include a

lemma force (h₀ : 0 < G N z e κ 0) (hH : 0 < G N z e κ H) : H<h := by
  by_contra! hle
  have hh := a.hp
  have hk := a.kp
  have hz := a.zp
  have hH' := hh.trans_le hle
  have he : 0 ≤ H*G N z e κ h-h*G N z e κ H-(H-h)*G N z e κ 0 := by
    have hd := sub_nonneg.mpr hle
    unfold G D base
    convert (show 0 ≤ h*H*(H-h)*
      (κ/8*(6*(1+z)^2+4*(1+z)*(h+H)+h^2+h*H+H^2)+
        (6+4*(h+H)+h^2+h*H+H^2)/24+z^2/16+(e-3*z/4)^2/3) by positivity) using 1
    ring
  linarith only [he,mul_nonpos_of_nonneg_of_nonpos hH'.le a.interval,
    mul_pos hh hH,mul_nonneg (sub_nonneg.mpr hle) h₀.le]

lemma low_k : κ ≤ 1/27 := by
  have hn := a.lo
  apply le_of_mul_le_mul_right _ (pow_pos (show 0<N by linarith) 3)
  linarith only [a.kappa,sq_nonneg (e-z/2),mul_nonneg (sq_nonneg (N-3))
    (show 0≤4*N-3 by linarith only [hn])]

lemma low_Q {M Z t:ℝ} (hn : N≤M) (hz : z≤Z) (hM : 1≤t)
    (ht : M*(M-3)^2 ≤ t) :
    (8-t-12*M*(5/14*Z)^2)/96 ≤ Q N z e := by
  have he : N*(N-3)^2 ≤ t := by
    rcases le_total N 3 with h|h
    · exact (near a.lo h).trans hM
    exact (far h hn).trans ht
  have hw := pow_le_pow_left₀ (show 0 ≤ e-z/2 by linarith only [a.e_floor,a.zp])
    (show e-z/2 ≤ 5/14*Z by linarith only [a.cap,hz]) 2
  unfold Q
  linarith only [he,mul_le_mul hn hw (sq_nonneg _) (show 0 ≤ M by linarith only [hn,a.lo])]

lemma D_floor {n₀ z₀ d:ℝ} (hn : n₀≤N) (hz : z≤z₀) (h₀ : 0≤H) (h₁ : H≤0.068)
    (hd : 6*d ≤ n₀-z₀-1-2*0.068^2) : d ≤ D N z H := by
  unfold D
  linarith only [hd,hn,hz,pow_le_pow_left₀ h₀ h₁ 2,mul_nonneg h₀
    (show 0≤N-z by linarith only [a.lo,a.zcap])]

lemma low_G (hn : N≤3.70) (h₀ : 0≤H) (h₁ : H≤0.068)
    (hc : 0 < 0.057-base H+H*0.091-(1+H+1/3)^4/(8*27)) : 0<G N z e κ H := by
  have hB : 0.091≤B N := by
    rw [B_simple]
    rcases le_total N 3 with h|h
    · linarith only [near a.lo h]
    linarith only [far h hn]
  have hq := a.low_Q hn a.zcap (t:=1.813) (by norm_num) (by norm_num)
  have hc' : 0.03 ≤ ((1+H)*N-1)/32-H*(1+H)/16+z*(1+H)/96 := by
    linarith only [a.lo,mul_nonneg h₀ (show 0≤N by linarith only [a.lo]),
      mul_le_mul h₁ (add_le_add_right h₁ 1) (by linarith only [h₀]) (by norm_num),
      mul_nonneg a.zp.le (show 0≤1+H by linarith only [h₀])]
  have hd : 0.17 ≤ D N z H := a.D_floor a.lo a.zcap h₀ h₁ (by norm_num)
  have he := mul_le_mul a.low_k (pow_le_pow_left₀ (show 0≤1+H+z by linarith only [h₀,a.zp])
    (add_le_add_right a.zcap (1+H)) 4) (by positivity) (by norm_num)
  have hs : -0.75*z ≤ e-3*z/4 := by linarith only [a.ep]
  have ht := mul_le_mul_of_nonneg_left hs (mul_nonneg h₀ a.zp.le)
  unfold G
  linarith only [hc,hq,he,mul_le_mul_of_nonneg_left hB h₀,
    mul_le_mul_of_nonneg_left hc' (sq_nonneg z),mul_nonneg (show 0≤D N z H by linarith only [hd])
      (sq_nonneg (e-3*z/4)),ht,mul_le_mul_of_nonneg_right h₁ (sq_nonneg z),sq_nonneg z]

lemma first_N (hh : h≤0.068) : 3.70<N := by
  by_contra! hn
  exact hh.not_gt (a.force (a.low_G hn le_rfl (by norm_num) (by norm_num [base]))
    (a.low_G hn (by norm_num) le_rfl (by norm_num [base])))

end Inputs
end Colouring.Continuum.Residual.Cubic
