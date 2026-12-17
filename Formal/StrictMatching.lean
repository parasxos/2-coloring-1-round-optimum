module

public import StrictMatchingLow
public import StrictMatchingHigh
public import StrictMatchingMiddle

@[expose] public section

/-!
Scalar exclusion for K06, alt-matching at 58fe40c.
This uses the matching comparison only in the middle rectangle.
-/
namespace Colouring.Matching
noncomputable section

variable {p d H r y ρ : ℝ}

theorem concave (h : Inputs p d H r y ρ) (δ w : ℝ) :
    (0.159-H)*poly p 0.104 y δ w + (H-0.104)*poly p 0.159 y δ w ≤
      (0.159-0.104)*poly p H y δ w := by
  unfold poly A V
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg p) (sq_nonneg (1-y)))
    (mul_nonneg (sub_nonneg.mpr h.hl) (sub_nonneg.mpr h.hu))]

theorem middle (h : Inputs p d H r y ρ) (hp : 2.90 ≤ p) (hp' : p ≤ 10/3)
    (hd : d ≤ 0.42) :
    0 < 0.6*Shell p d H r y ρ + 0.4*Other p d H r y ρ := by
  have hd' : 0 < d := by linarith [h.dl]
  have e₁ := middleBottom h hp hp' hd
  have e₂ : 1.08*d^2 < 32*F p ρ + d^2*poly p 0.159 y 0.30 0.4 := by
    linarith only [fNonneg h,mul_le_mul_of_nonneg_left (middleUpper hp hp' y) (sq_nonneg d),
      pow_pos hd' 2]
  have e : 1.08*d^2 < 32*F p ρ + d^2*poly p H y 0.30 0.4 := by
    rcases h.hu.eq_or_lt with he|hl
    · rw [he]; exact e₂
    · linarith only [mul_le_mul_of_nonneg_left (concave h 0.30 0.4) (sq_nonneg d),
        mul_lt_mul_of_pos_left e₁ (sub_pos.mpr hl),
        mul_le_mul_of_nonneg_left e₂.le (sub_nonneg.mpr h.hl)]
  have b := blended h (by norm_num) h.dl (by norm_num : (0.4:ℝ) ≤ 2/5)
  linarith only [e,b,(bBounds h).1,mul_nonneg h.rl (middleArea h hp hd)]

/-- K06 positivity obstruction for normalized scalar data. -/
theorem exclusion (h : Inputs p d H r y ρ) (hs : Shell p d H r y ρ ≤ 0)
    (ho : 2.90 ≤ p → p ≤ 10/3 → d ≤ 0.42 → Other p d H r y ρ ≤ 0) : False := by
  rcases le_total p 2.90 with e|e
  · exact (low h e).not_ge hs
  rcases le_total (10/3) p with e'|e'
  · exact (high h e').not_ge hs
  rcases le_total 0.42 d with hd|hd
  · exact (far h e hd).not_ge hs
  linarith only [middle h e e' hd,hs,ho e e' hd]

#print axioms exclusion
end
end Colouring.Matching
