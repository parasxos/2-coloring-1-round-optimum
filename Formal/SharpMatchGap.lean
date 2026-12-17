module

public import SharpMatchNet
public import StrictMatchingGap

@[expose] public section


/-! K06. Use the actual integrated score, in the stripped central units.
The bound at the matching ratio and the expenditure on the observed
upper interval are the only two trial inequalities needed. -/
namespace Colouring.Matching
noncomputable section
theorem compare_gap {K D H z q a ρ f Q κ x b N FQ : ℝ} {S:ℝ}
    (hk : 0.235 < K) (hk' : K ≤ 0.688) (hK : 2*H ≤ K)
    (hD : D ≤ 0.23) (hz : 0 ≤ z) (hz' : 1.8*z ≤ D) (hz'' : z ≤ 0.068)
    (ha : 0 ≤ a) (ha' : a ≤ 0.011) (hH' : H ≤ 0.159) (hq : q ≤ 0.56)
    (hr : 0.32218 ≤ ρ) (hr' : ρ ≤ 0.32219)
    (he : K-D = 1+2*H-2*q) (_hf : 0 ≤ f) (hef : K+D+2*f = 1-z)
    (hn : 3.90 ≤ N) (hn' : N ≤ 3.94) (hx : 0 ≤ x) (hex : x = (K*N-(1-z))/2) (hb : b ≤ D)
    (hQ : Q₀ ≤ Q) (hc : κ ≤ κ₀)
    (hdel : 4*Q₀-1/6-H/4+0.084^3/12+z*(0.040625-9*z/64) ≤ 0)
    (hfq : (1-K^2)*(K-ρ)^2*(3-2*ρ*K-K^2)/48 ≤ FQ)
    (hm : 32*a*(x*f+x^2/2+x*b/2-(H+z/2)*(f+z)) ≥
      32*P₀ K D H z N FQ - (4*K/3)*max (K*N-(1-z)) D*D^2)
    (hs : 0.30 ≤ D/K → D/K < 0.725 → a/K^2 < D/K*(1-D/K) → S ≤ (f/K)*(D/K)^2/4+C (D/K)*(a/K^2))
    (hl : Q-1/24-κ*(1+D/K)^4/8+(D/K)^3/24+(f/K)*(D/K)^2/4+P₀ K D H z N FQ/K^4+
        (a/K^2)*((f/K)^2/2+(H+z/2)*(f+z)/K^2) ≤ S) :
    D/K < 0.30 := by
  by_contra! h
  have k : 0 < K := by linarith
  have hd := (le_div_iff₀ k).mp h
  have d : 0 < D := by linarith
  obtain ⟨e₁,e₂,e₃⟩ := domain hz hz'' hk hd hD hq ha' he hdel
  have i := scaleInputs hk hk' hK hd hD hz hz' ha ha' e₁.le hH' e₂.le hr hr'
  have hu := hs h e₂ e₃
  have dy : D/K*(z/D) = z/K := by field_simp
  have ht : f/K = T₀ (1/K) (D/K) - D/K*(z/D)/2 := by
    rw [dy]; unfold T₀; field_simp; linarith
  have e : (K*N-(1-z))/K = N-1/K+D/K*(z/D) := by rw [dy]; field_simp; ring
  have hm' := scaleMatch k hm
  rw [e] at hm'
  have xx : x/K = (N-1/K+D/K*(z/D))/2 := by rw [← e,hex]; ring
  apply combine i ht _ (div_nonneg hx k.le) xx (div_le_div_of_nonneg_right hb k.le)
    (by linarith) hn' hQ hc (scaleLower k d hz hn hfq) _ hu
  · rw [dy] at *
    exact hm'
  · rw [dy]; field_simp; linarith
  · rw [dy,show (H*(1/K)+z/K/2)*(f/K+z/K) = (H+z/2)*(f+z)/K^2 by ring]
    exact hl

#print axioms compare_gap
end
end Colouring.Matching
