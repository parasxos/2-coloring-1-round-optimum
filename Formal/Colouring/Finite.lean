module

public import Colouring.Baseline
public import Colouring.Bounds
public import Colouring.Compression
public import Colouring.Counts
public import Colouring.Loss
public import Colouring.RewardCount
public import Colouring.Six

@[expose] public section


namespace Colouring
open Finset
open scoped Classical
variable {n : ℕ}

theorem bonus_cap (f : Rule n) (hf : Alt f) :
    27 * total (bonus f) ≤ 6 * total (@shell4 n) + 3 * (n:ℝ)^3 := by
  refine le_trans ?_ shell_cube_le
  unfold total bonus
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  rw [mul_comm]
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<27)).mp (reward_bound f hf l)

/-- The polynomial error accounts for repeated indices and reflected ties. -/
theorem compressed_bound (f : Rule n) (hf : Alt f) :
    (13/54:ℝ) * n^4 - 7*(n:ℝ)^3 ≤ cost f := by
  have B := baseline_bound f
  rw [reverse_ascend] at B
  have h : 0 ≤ (n:ℝ)^3 := by positivity
  linarith only [B, loss_bound f hf, folding f, folding (dual f), six_bound f,
    bonus_cap f hf, shell_half_le (n := n), inc_lower (n := n), inc_upper (n := n), h]

theorem finite_bound (n : ℕ) (_hn : 1 ≤ n) (f : Rule n) :
    (13/54:ℝ) * n^4 - 7*(n:ℝ)^3 ≤ cost f := by
  obtain ⟨g,hg,hcost⟩ := finite_compression f
  exact (compressed_bound g hg).trans hcost
end Colouring
