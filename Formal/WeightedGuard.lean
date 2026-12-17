module

public import TreeDiscriminant

@[expose] public section


/-! W10. The common lower bound for K comes from the shell budget.
There is no lower bound of 0.308 required on K minus displacement. -/
namespace Colouring.Weighted

theorem shell_guard {i J K H z : ℝ} (hi : 0 ≤ i) (hj : 0 ≤ J) (hk : K = 1-i-J)
    (hh : 0.10395 ≤ H) (hz : 0 ≤ z) (hz' : z ≤ 0.068)
    (hs : 0 ≤ i*J*(K-2*H)-H^2+0.072*z^2) : 0.29 < K := by
  have he : 0.10395^2-0.072*0.068^2 ≤ i*J*(K-2*H) := by
    linarith only [hs,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.10395) hh 2,
      pow_le_pow_left₀ hz hz' 2]
  have hp : 0 < K-2*H := pos_of_mul_pos_right
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.10395^2-0.072*0.068^2) he) (mul_nonneg hi hj)
  have hc : i*J ≤ (1-K)^2/4 := by rw [hk]; linarith only [sq_nonneg (i-J)]
  by_contra! h
  have h₁ := mul_le_mul hc (show K-2*H ≤ K-2*0.10395 by linarith) hp.le (by positivity)
  have h₂ : (1-K)^2*(K-2*0.10395) ≤ (1-0.29)^2*(0.29-2*0.10395) := by
    have hu : 0 ≤ K^2-(2+2*0.10395-0.29)*K+(1+4*0.10395)-(2+2*0.10395-0.29)*0.29 := by
      linarith only [sq_nonneg K,h]
    linarith only [mul_nonneg (sub_nonneg.mpr h) hu]
  linarith only [he,h₁,h₂]

#print axioms shell_guard
end Colouring.Weighted
