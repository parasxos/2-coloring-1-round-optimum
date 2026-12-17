module

public import TreeCutRows

@[expose] public section


/-! The two normalized quadratic forms. Only the mixed term in the
crossing displacement and common area needs a determinant estimate. -/

noncomputable section
namespace Colouring.Sharp.CutBudget.Row

variable {a : Row} {x y p s χ : ℝ}

theorem flat_sum (h : a.Valid) (hy : 0 ≤ y) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hχ : 0 < χ) (hw : y+p+s ≤ χ) :
    (a.J*s)*(a.zW*(a.J*p)+a.zE*(a.E*y)) < a.c*χ^2 := by
  let m := max 0 (max (a.zW*a.J^2/4) (a.zE*a.E*a.J/4))
  have hm : 0 ≤ m := le_max_left _ _
  have h₁ : a.zW*a.J^2/4 ≤ m := le_max_of_le_right (le_max_left _ _)
  have h₂ : a.zE*a.E*a.J/4 ≤ m := le_max_of_le_right (le_max_right _ _)
  have h₃ : m < a.c := max_lt h.cost (max_lt h.zeroW h.zeroE)
  have hs₁ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg hp hs)
  have hs₂ := mul_le_mul_of_nonneg_right h₂ (mul_nonneg hy hs)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) hm
  have hc := mul_lt_mul_of_pos_right h₃ (sq_pos_of_pos hχ)
  linarith only [hs₁,hs₂,hq,hc,mul_nonneg hm (sq_nonneg (y+p-s))]

theorem minor (h : a.Valid) (hx : 0 < x) (hs : 0 ≤ s) :
    a.zz*(a.Z*x)^2 + a.zt*(a.Z*x)*(a.R*s) < a.c*(x+s)^2 := by
  have h₁ := mul_pos (sub_pos.mpr h.determinant) (sq_pos_of_pos hx)
  have h₂ : 0 < a.diag*x^2 + a.c*s^2 - 2*a.mix*x*s := by
    apply pos_of_mul_pos_right _ h.cost.le
    linarith only [h₁,sq_nonneg (a.mix*x-a.c*s)]
  have h₃ : a.zt*a.Z*a.R/2-a.c ≤ a.mix := le_max_left _ _
  unfold diag at h₂
  linarith only [h₂,mul_le_mul_of_nonneg_right h₃ (mul_nonneg hx.le hs)]

theorem mid_sum (h : a.Valid) (hx : 0 < x) (hy : 0 ≤ y) (hp : 0 ≤ p) (hs : 0 ≤ s)
    (hw : y+x+p+s ≤ χ) :
    a.zz*(a.Z*x)^2 + a.ze*(a.Z*x)*(a.E*y) + a.b*(a.Z*x)*(a.J*p) +
    a.zt*(a.Z*x)*(a.R*s) + a.et*(a.E*y)*(a.R*s) + a.wt*(a.J*p)*(a.R*s)
        < a.c*χ^2 := by
  have h₁ := mul_le_mul_of_nonneg_right h.ze (mul_nonneg hx.le hy)
  have h₂ := mul_le_mul_of_nonneg_right h.zw (mul_nonneg hx.le hp)
  have h₃ := mul_le_mul_of_nonneg_right h.et (mul_nonneg hy hs)
  have h₄ := mul_le_mul_of_nonneg_right h.wt (mul_nonneg hp hs)
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hw 2) h.cost.le
  linarith only [minor h hx hs,h₁,h₂,h₃,h₄,hq,mul_nonneg h.cost.le (sq_nonneg (y+p))]

end Colouring.Sharp.CutBudget.Row
