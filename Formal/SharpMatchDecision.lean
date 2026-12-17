module

public import SharpMatchLarge

@[expose] public section


/-! K10. The lower price and the two upper tests contradict the
strict polynomial margin, in the same normalization on both sides. -/
noncomputable section
namespace Colouring.Matching.Slim
open Colouring.Continuum Residual.Arms.Step
variable {p d H r y ρ lo hi T c a v b : ℝ}

def allowed (T d r:ℝ):=(T-limit d)*3*d^2/16+limit d*Large.GH d+(limit d+limit d^2/2)*r

private lemma incompatible {Q κ R S U:ℝ} (s:Region p d H r y ρ) (ht:(0.932*p-1-d)/2≤T)
    (hq:Q₀≤Q) (hk:κ≤κ₀)
    (hr:W p d H≤R)
    (hu:F p ρ+d^2*quad p d H y/32≤U)
    (h₁:Q-1/24-κ*(1+d)^4/8+d^3/24+T*d^2/4+U+r*R≤S)
    (h₂:S≤allowed T d r) : False := by
  have hh:=s.positive
  unfold cost B at hh
  unfold allowed at h₂
  linarith only [hh,h₁,h₂,hu,hq,mul_le_mul_of_nonneg_right hk (show 0≤(1+d)^4 by positivity),
    mul_le_mul_of_nonneg_right ht (sq_nonneg d),mul_le_mul_of_nonneg_left hr s.rl]

theorem decision {Q κ K D H z N A FQ R S f : ℝ} (hk:0<K) (hku:K≤0.625)
    (hd:0<D) (hdu:D/K<0.30) (hh:0.104≤H) (hhu:H≤0.127) (hv:2*H≤K)
    (ha:0≤A) (hau:A≤0.011) (hz:0≤z) (hzu:z≤0.068)
    (hn:3.90≤N) (hq:Q₀≤Q) (hκ:κ≤κ₀) (hρ:ρ≤0.3222)
    (he:K+D+2*f=1-z)
    (hfq:(1-K^2)*(K-ρ)^2*(3-2*ρ*K-K^2)/48≤FQ)
    (hr:R=(f/K)^2/2+(H+z/2)*(f+z)/K^2)
    (hactive:R≤(1+D/K)^2/4+limit (D/K)+limit (D/K)^2/2)
    (h₁:Q-1/24-κ*(1+D/K)^4/8+(D/K)^3/24+(f/K)*(D/K)^2/4+
      P₀ K D H z N FQ/K^4+(A/K^2)*R≤S)
    (h₂:S≤allowed (f/K) (D/K) (A/K^2)) : False := by
  have hdy:D/K*(z/D)=z/K:=by field_simp
  have ht:f/K=T₀ (1/K) (D/K)-D/K*(z/D)/2:=by
    rw [hdy];unfold T₀;field_simp;linarith only [he]
  have hw:W (1/K) (D/K) H≤R:=by
    have hu:0≤H*(1/K):=mul_nonneg (by linarith only [hh]) (by positivity)
    have h₀:=area ht hu (by rw [hdy];positivity)
    rw [hdy,show (H*(1/K)+z/K/2)*(f/K+z/K)=(H+z/2)*(f+z)/K^2 by ring] at h₀
    exact h₀.trans_eq hr.symm
  have hs:Region (1/K) (D/K) H (A/K^2) (z/D) ρ := by
    refine ⟨(le_div_iff₀ hk).mpr (by linarith only [hku]),by positivity,hdu.le,
      hh,hhu,?_,by positivity,?_,by positivity,hρ,hw.trans hactive⟩
    · field_simp;linarith only [hv]
    field_simp;linarith only [hau]
  exact incompatible hs (by field_simp;linarith only [he,hzu]) hq hκ hw
    (scaleLower hk hd hz hn hfq) h₁ h₂

#print axioms decision
end Colouring.Matching.Slim
