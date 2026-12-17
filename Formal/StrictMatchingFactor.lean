module

public import StrictMatchingBounds

@[expose] public section

/-!
Elementary endpoint comparison for the displacement factor.
-/
namespace Colouring.Matching
noncomputable section

def distance (x : ℝ) := (x^2-1)*(3.1-x)^2
def rem₄ (s t x : ℝ) :=
  -x^2+(6.2-s-t)*x-(s^2+t^2+s*t-6.2*(s+t)+8.61)
def test (s t : ℝ) : Prop :=
  (0 ≤ rem₄ s t s ∧ 0 ≤ rem₄ s t t) ∨ (t+t)*(3.1-s)^2 ≤ (t^2-1)*(6.2-2*t)

variable {s p t d H r y ρ : ℝ}

theorem distanceMin (hs : 1.45 ≤ s) (ht : t ≤ 3.1)
    (h : s < t) (hp : s ≤ p) (hp' : p ≤ t) (e : test s t) :
    min (distance s) (distance t) ≤ distance p := by
  have a := sub_nonneg.mpr hp
  have b := sub_nonneg.mpr hp'
  have c := sub_pos.mpr h
  rcases e with ⟨es,et⟩|et
  · have u : 0 ≤ rem₄ s t p := by
      apply nonneg_of_mul_nonneg_right _ c
      have u₁ := mul_nonneg b es
      have u₂ := mul_nonneg a et
      unfold rem₄ at u₁ u₂ ⊢
      linarith only [u₁,u₂,mul_nonneg (mul_nonneg a b) c.le]
    apply le_of_mul_le_mul_left _ c
    have e₁ := mul_le_mul_of_nonneg_left (min_le_left (distance s) (distance t)) b
    have e₂ := mul_le_mul_of_nonneg_left (min_le_right (distance s) (distance t)) a
    have e₃ := mul_nonneg (mul_nonneg (mul_nonneg c.le a) b) u
    unfold rem₄ at e₃
    unfold distance at e₁ e₂ ⊢
    linarith only [e₁,e₂,e₃]
  · apply (min_le_right _ _).trans
    have e₁ : (t+p)*(3.1-p)^2 ≤ (t+t)*(3.1-s)^2 := by
      apply mul_le_mul (by linarith) _ (sq_nonneg _) (by linarith)
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e₂ : (t^2-1)*(6.2-2*t) ≤ (t^2-1)*(6.2-p-t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by nlinarith)
    unfold distance
    linarith only [mul_le_mul_of_nonneg_left (e₁.trans (et.trans e₂)) b]

theorem fBound (h : Inputs p d H r y ρ) (hs : 1.45 ≤ s) (hp : s ≤ p)
    (hp' : p ≤ 3.1) :
    0.00216*(3-0.65/s-1/s^2)*distance p ≤ F p ρ := by
  have e := fFactor h hs hp
  have a : 0 ≤ p^2-1 := by nlinarith [h.pl]
  have w : 0.32218*(3.1-p) ≤ 1-ρ*p := by
    linarith only [mul_le_mul_of_nonneg_right h.xu (by linarith : 0 ≤ p),
      mul_nonneg (sub_nonneg.mpr hp') (by norm_num : (0:ℝ) ≤ 0.00001)]
  have w' : 0.00216*48*(3.1-p)^2 ≤ (1-ρ*p)^2 := by
    linarith only [mul_self_le_mul_self (show 0 ≤ 0.32218*(3.1-p) by
        exact mul_nonneg (by norm_num) (sub_nonneg.mpr hp')) w, sq_nonneg (3.1-p)]
  have u := mul_le_mul (mul_le_mul_of_nonneg_left w' a) e.2 e.1 (mul_nonneg a (sq_nonneg _))
  unfold F distance
  linarith only [u]

theorem fHigh (h : Inputs p d H r y ρ) (hp : 10/3 ≤ p) : 0.003 < F p ρ := by
  have e := fFactor h (by norm_num : (1.45:ℝ) ≤ 10/3) hp
  have a : (10/3)^2-1 ≤ p^2-1 :=
    sub_le_sub (pow_le_pow_left₀ (by norm_num) hp 2) (le_refl _)
  have w : 0.32218*(10/3)-1 ≤ ρ*p-1 :=
    sub_le_sub (mul_le_mul h.xl hp (by norm_num) (by linarith [h.xl])) (le_refl _)
  have u := mul_le_mul (mul_le_mul a (mul_self_le_mul_self (by norm_num) w)
    (mul_self_nonneg _) (by linarith)) e.2 e.1
    (mul_nonneg (by linarith) (mul_self_nonneg _))
  unfold F
  linarith only [u]

#print axioms distanceMin
#print axioms fBound
#print axioms fHigh
end
end Colouring.Matching
