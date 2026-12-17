module

public import StrictMatching
public import StrictMatchingScale
public import StrictMatchingIntegral

@[expose] public section

/-!
Assembly of K06 starting with the scalar matching and weighted-shell comparisons.
The geometric construction of these comparisons and pointwise bounds on
the actual shell counts are separate dependencies.
-/
namespace Colouring.Matching
open MeasureTheory
noncomputable section

theorem combine {p d H r y ρ N X T b Q κ P S : ℝ}
    (h : Inputs p d H r y ρ) (ht : T = T₀ p d-d*y/2) (hz : d*y ≤ 0.068*p)
    (hx : 0 ≤ X) (he : X = (N-p+d*y)/2) (hb : b ≤ d) (hn : 1 ≤ N) (hn' : N ≤ 3.94)
    (hq : Q₀ ≤ Q) (hc : κ ≤ κ₀)
    (hp : F p ρ+d^2*quad p d H y/32 ≤ P)
    (hl : Q-1/24-κ*(1+d)^4/8+d^3/24+T*d^2/4+P+
      r*(T^2/2+(H*p+d*y/2)*(T+d*y)) ≤ S)
    (hu : S ≤ T*d^2/4+C d*r)
    (hm : P - d^2*max (N-p+d*y) d /24 + r*((H*p+d*y/2)*(T+d*y)-
      (X*T+X^2/2+X*b/2)) ≤ 0) : False := by
  have hh : 0 ≤ H*p := mul_nonneg (by linarith [h.hl]) (by linarith [h.pl])
  have hd : 0 ≤ d := by linarith [h.dl]
  have hy := mul_nonneg hd h.yl
  apply exclusion h
  · have a := mul_le_mul_of_nonneg_left (area ht hh hy) h.rl
    unfold Shell B
    linarith only [a,hp,hl,hu,hq,mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (1+d)^4)]
  · intro _ eu ed
    have m : max (N-p+d*y) d ≤ 3.94-p+d*y := max_le (by linarith) (by linarith)
    have a := match_weight ht hh hd hy hz hx he hb hn hn'
    unfold Other
    linarith only [hp,hm,mul_le_mul_of_nonneg_left a h.rl,mul_le_mul_of_nonneg_left m (sq_nonneg d)]

/-- K06 in original units. The shell estimates only need to hold when the
large-gap and small-area hypotheses for the pointwise argument are met. -/
theorem gap {K D H z q a ρ f Q κ x b N FQ : ℝ} {σ : ℝ → ℝ}
    (hk : 0.235 < K) (hk' : K ≤ 0.688) (hK : 2*H ≤ K)
    (hD : D ≤ 0.23) (hz : 0 ≤ z) (hz' : 1.8*z ≤ D) (hz'' : z ≤ 0.068)
    (ha : 0 ≤ a) (ha' : a ≤ 0.011) (hH' : H ≤ 0.159) (hq : q ≤ 0.56)
    (hr : 0.32218 ≤ ρ) (hr' : ρ ≤ 0.32219)
    (he : K-D = 1+2*H-2*q) (hf : 0 ≤ f) (hef : K+D+2*f = 1-z)
    (hn : 3.90 ≤ N) (hn' : N ≤ 3.94) (hx : 0 ≤ x) (hex : x = (K*N-(1-z))/2) (hb : b ≤ D)
    (hQ : Q₀ ≤ Q) (hc : κ ≤ κ₀)
    (hdel : 4*Q₀-1/6-H/4+0.084^3/12+z*(0.040625-9*z/64) ≤ 0)
    (hfq : (1-K^2)*(K-ρ)^2*(3-2*ρ*K-K^2)/48 ≤ FQ)
    (hm : 32*a*(x*f+x^2/2+x*b/2-(H+z/2)*(f+z)) ≥
      32*P₀ K D H z N FQ - (4*K/3)*max (K*N-(1-z)) D*D^2)
    (hi : IntervalIntegrable σ volume 0 (f/K))
    (hs : 0.30 ≤ D/K → D/K < 0.725 → a/K^2 < D/K*(1-D/K) → ShellBounds σ (f/K) (D/K) (a/K^2))
    (hl : Q-1/24-κ*(1+D/K)^4/8+(D/K)^3/24+(f/K)*(D/K)^2/4+P₀ K D H z N FQ/K^4+
        (a/K^2)*((f/K)^2/2+(H+z/2)*(f+z)/K^2) ≤ ∫ l in (0:ℝ)..(f/K), σ l) :
    D/K < 0.30 := by
  by_contra! h
  have k : 0 < K := by linarith
  have hd := (le_div_iff₀ k).mp h
  have d : 0 < D := by linarith
  obtain ⟨e₁,e₂,e₃⟩ := domain hz hz'' hk hd hD hq ha' he hdel
  have i := scaleInputs hk hk' hK hd hD hz hz' ha ha' e₁.le hH' e₂.le hr hr'
  have hu := shellIntegral (div_nonneg hf k.le) (div_nonneg d.le k.le) i.rl hi (hs h e₂ e₃)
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

#print axioms gap
end
end Colouring.Matching
