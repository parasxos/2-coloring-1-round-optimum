module

public import StrictMatchingWeight

@[expose] public section

/-!
Scalar terms of matching (2) and (6) in the original length units.
-/
namespace Colouring.Matching
noncomputable section

def P₀ (K D H z N FQ : ℝ) : ℝ :=
  FQ + (z^2*(N-3-2*H+2*K^2+4*z*K/3) +
    (8*H*(K-H)+4*K*z+2*z^2)*(z-D)^2)/32

variable {K D H z N FQ ρ a f q x b : ℝ}

theorem scaleLower (hk : 0 < K) (hd : 0 < D) (hz : 0 ≤ z)
    (hn : 3.90 ≤ N) (hfq : (1-K^2)*(K-ρ)^2*(3-2*ρ*K-K^2)/48 ≤ FQ) :
    F (1/K) ρ + (D/K)^2*quad (1/K) (D/K) H (z/D)/32 ≤ P₀ K D H z N FQ / K^4 := by
  have ef : F (1/K) ρ = ((1-K^2)*(K-ρ)^2*(3-2*ρ*K-K^2)/48) / K^4 := by
    unfold F
    field_simp
  have eq : (D/K)^2 * quad (1/K) (D/K) H (z/D) =
      (z^2*(0.9-2*H+2*K^2) + (8*H*(K-H)+4*K*z)*(z-D)^2)/K^4 := by
    unfold quad A V
    field_simp
    ring
  rw [ef,eq]
  unfold P₀
  field_simp
  linarith only [hfq,mul_le_mul_of_nonneg_left hn (sq_nonneg z),
    mul_nonneg (pow_nonneg hz 3) hk.le, mul_nonneg (sq_nonneg z) (sq_nonneg (z-D))]

theorem scaleMatch (hk : 0 < K)
    (hm : 32*a*(x*f+x^2/2+x*b/2-(H+z/2)*(f+z)) ≥
      32*P₀ K D H z N FQ - (4*K/3)*max (K*N-(1-z)) D*D^2) :
    P₀ K D H z N FQ/K^4 - (D/K)^2 * max ((K*N-(1-z))/K) (D/K) / 24 +
      (a/K^2)*((H*(1/K)+(z/K)/2)*(f/K+z/K) -
        ((x/K)*(f/K)+(x/K)^2/2+(x/K)*(b/K)/2)) ≤ 0 := by
  rw [max_div_div_right hk.le]
  field_simp
  linarith only [hm]

theorem scaleInputs (hk : 0.235 < K) (hk' : K ≤ 0.688) (hK : 2*H ≤ K)
    (hd : 0.30*K ≤ D) (hd' : D ≤ 0.23) (hz : 0 ≤ z) (hz' : 1.8*z ≤ D)
    (ha : 0 ≤ a) (ha' : a ≤ 0.011) (hH : 0.104 ≤ H) (hH' : H ≤ 0.159)
    (hD : D/K ≤ 0.725) (hr : 0.32218 ≤ ρ) (hr' : ρ ≤ 0.32219) :
    Inputs (1/K) (D/K) H (a/K^2) (z/D) ρ := by
  have k : 0 < K := by linarith
  have e : 0 < D := by linarith
  refine ⟨(le_div_iff₀ k).mpr (by linarith), (le_div_iff₀ k).mpr hd,hD,?_,
    hH,hH',?_,by positivity,?_,by positivity,(div_le_iff₀ e).mpr (by linarith),hr,hr'⟩
  · field_simp
    linarith
  · field_simp
    linarith
  · field_simp
    linarith

#print axioms scaleLower
#print axioms scaleMatch
#print axioms scaleInputs
end
end Colouring.Matching
