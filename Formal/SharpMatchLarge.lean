module

public import SharpMatchNarrow

@[expose] public section


/-! K10. For large inverse lengths the active-pair bound cuts off
the neighborhood of the binary root. The supporting lines and
squares below avoid any interval subdivision near this root. -/
noncomputable section
namespace Colouring.Matching.Slim
open Colouring.Continuum Residual.Arms.Step
variable {p d H r y ρ lo hi T c a v b : ℝ}

namespace Region
variable (s:Region p d H r y ρ)
include s


lemma positive_short (hp:2.65≤p) (hd:d≤5/24) : 0<cost p d H r y ρ := by
  have hv : 1.28≤quad p d H y:=s.quad_floor (a:=6.53) (v:=1.597) hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hu:=s.bound_short hd
  have he:0.327*(1-0.3222*(2.343+2.55*d))^2 ≤ F p ρ := by
    refine le_trans ?_ (s.root_floor (c:=0.327) hp (by norm_num) (by norm_num))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hd])
      (by linarith only [hu,mul_le_mul_of_nonneg_right s.xu (by linarith only [hp] : 0≤p)]) 2) (by norm_num)
  have ht:=s.simple (he.trans (le_add_of_nonneg_right (s.high_area hp)))
    (show 0.932*2.65+1.28≤0.932*p+quad p d H y by linarith only [hp,hv]) (s.short_price hd)
  rw [short_limit hd] at ht
  apply lt_of_lt_of_le _ ht
  linarith only [sq_nonneg (d-5/24),hd,mul_nonneg (sq_nonneg (d-5/24))
    (show 0≤d+2*(5/24) by linarith only [s.dl])]

omit s in
private lemma positive_long_of {X a:ℝ} (_hd:5/24≤d) (hd':d≤0.30)
    (hx : 0<X+0.00205-0.0375*d+((a-1)/32-0.0266)*d^2+0.1788*d^3)
    (hy : 0<X+0.00205-0.0178*d+((a-1)/32-0.0266-0.0712*0.30)*d^2) :
    0<X+0.00205-0.0178*d+((a-1+6*d)/32-0.0266)*d^2-0.0087*d^3-d*Large.G d := by
  unfold Large.G
  rcases le_total (d^2/4) 0.0197 with he|he
  · rw [max_eq_left he]
    linarith only [hx]
  rw [max_eq_right he]
  linarith only [hy,mul_le_mul_of_nonneg_right hd' (sq_nonneg d)]

lemma large_d (hp:2.65≤p) (hd:5/24≤d) {X a:ℝ}
    (hf:X≤F p ρ) (ha:a≤0.932*p+quad p d H y)
    (hx : 0<X+0.00205-0.0375*d+((a-1)/32-0.0266)*d^2+0.1788*d^3)
    (hy : 0<X+0.00205-0.0178*d+((a-1)/32-0.0266-0.0712*0.30)*d^2) :
    0<cost p d H r y ρ := by
  have h:=s.simple (hf.trans (le_add_of_nonneg_right (s.high_area hp))) ha
    (le_refl (limit d*Large.GH d))
  rw [long_limit hd,s.long_price hd] at h
  exact lt_of_lt_of_le (positive_long_of hd s.du hx hy) h

lemma large_low (hp:2.65≤p) (hu:p≤2.85) (hd:5/24≤d) : 0<cost p d H r y ρ := by
  have hv : 1.28≤quad p d H y:=s.quad_floor (a:=6.53) (v:=1.597) hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine s.large_d hp hd (X:=0.00218) (a:=0.932*2.65+1.28) ?_
    (by linarith only [hp,hv]) ?_ ?_
  · have he:=s.root_floor (c:=0.327) hp (by norm_num) (by norm_num)
    have ht:1-0.3222*2.85≤1-ρ*p:=by
      linarith only [hu,mul_le_mul_of_nonneg_right s.xu (by linarith only [hp] : 0≤p)]
    linarith only [he,pow_le_pow_left₀ (by norm_num) ht 2]
  · linarith only [sq_nonneg (d-5/24),hd,mul_nonneg (sq_nonneg (d-5/24))
      (show 0≤d+2*(5/24) by linarith only [s.dl])]
  linarith only [sq_nonneg (d-0.24),s.dl]

lemma large_mid (hp:2.85≤p) (hu:p≤2.92) (hd:5/24≤d) : 0<cost p d H r y ρ := by
  have hv : 1.35≤quad p d H y:=s.quad_floor (a:=7.24) (v:=1.668) hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine s.large_d (by linarith only [hp]) hd (X:=0.00137) (a:=0.932*2.85+1.35) ?_
    (by linarith only [hp,hv]) ?_ ?_
  · have he:=s.root_floor (c:=0.393) hp (by norm_num) (by norm_num)
    have ht:1-0.3222*2.92≤1-ρ*p:=by
      linarith only [hu,mul_le_mul_of_nonneg_right s.xu (by linarith only [hp] : 0≤p)]
    linarith only [he,pow_le_pow_left₀ (by norm_num) ht 2]
  · linarith only [sq_nonneg (d-5/24),hd,mul_nonneg (sq_nonneg (d-5/24))
      (show 0≤d+2*(5/24) by linarith only [s.dl])]
  linarith only [sq_nonneg (d-0.20),s.dl]

lemma large_high (hp:2.92≤p) (hd:5/24≤d) : 0<cost p d H r y ρ := by
  have hv : 1.38≤quad p d H y:=s.quad_floor (a:=7.508) (v:=1.6916) hp (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he:=s.root_floor (c:=0.416) hp (by norm_num) (by norm_num)
  have ht:1-0.3222*(2.132+3.57*d)≤1-ρ*p:=by
    linarith only [s.bound_long hd,mul_le_mul_of_nonneg_right s.xu (by linarith only [hp] : 0≤p)]
  refine s.large_d (by linarith only [hp]) hd (X:=0.416*(1-ρ*p)^2) (a:=0.932*2.92+1.38)
    he (by linarith only [hp,hv]) ?_ ?_
  · linarith only [sq_nonneg (1-ρ*p-0.031),ht,sq_nonneg (d-0.244),sq_nonneg (d-0.249),
      mul_nonneg (sq_nonneg (d-0.2455)) (show 0≤d+0.491 by linarith only [s.dl])]
  linarith only [sq_nonneg (1-ρ*p),sq_nonneg (d-0.19),s.dl]

theorem positive : 0<cost p d H r y ρ := by
  rcases le_total p 2.65 with hp|hp
  · exact s.positive_low hp
  rcases le_total d (5/24) with hd|hd
  · exact s.positive_short hp hd
  rcases le_total p 2.85 with h₁|h₁
  · exact s.large_low hp h₁ hd
  rcases le_total p 2.92 with h₂|h₂
  · exact s.large_mid h₁ h₂ hd
  exact s.large_high h₂ hd

#print axioms positive
end Region
end Colouring.Matching.Slim
