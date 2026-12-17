module

public import StrictMatchingFactor

@[expose] public section

/-!
Both H endpoints in the middle rectangle, with comparison weights 3/5 and 2/5.
-/
namespace Colouring.Matching
noncomputable section

variable {p d H r y ρ : ℝ}

theorem middleArea (h : Inputs p d H r y ρ) (hp : 2.90 ≤ p) (hd : d ≤ 0.42) :
    0 ≤ W p d H - 0.6*C d - 0.4*R p d := by
  have hd' : 0 < d := by linarith [h.dl]
  have e : L d ≤ 0.1821 := (div_le_iff₀ (by positivity : 0 < 2+4*d)).mpr (by linarith)
  have hc : C d ≤ 0.199 := by
    unfold C
    linarith only [e,mul_self_le_mul_self (show 0 ≤ L d by unfold L; positivity) e]
  have hw : W 2.90 d 0.104 ≤ W p d H := by
    have e₁ : 0 ≤ T₀ 2.90 d := by unfold T₀; linarith
    have e₂ : T₀ 2.90 d ≤ T₀ p d := by unfold T₀; linarith
    have e₃ := mul_le_mul h.hl hp (by norm_num) (by linarith [h.hl])
    unfold W
    linarith only [mul_self_le_mul_self e₁ e₂, mul_le_mul e₃ e₂ e₁ (by linarith)]
  have hr : R p d ≤ R 2.90 d := by
    unfold R
    linarith only [mul_le_mul_of_nonneg_left hp hd'.le]
  have u : 0 ≤ W 2.90 d 0.104 - 0.6*0.199 - 0.4*R 2.90 d := by
    unfold W R T₀
    linarith only [hd,sq_nonneg (0.42-d)]
  linarith only [hw,hr,hc,u]

theorem middleUpper (hp : 2.90 ≤ p) (hp' : p ≤ 10/3) (y : ℝ) :
    1.09 ≤ poly p 0.159 y 0.30 0.4 := by
  have v : 1.98 ≤ V p 0.159 := by
    unfold V
    linarith only [hp,hp',mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')]
  have a : 0.582*2.90^2 + 2 ≤ A p 0.159 := by
    unfold A
    linarith only [pow_le_pow_left₀ (by norm_num) hp 2]
  unfold poly
  linarith only [hp,mul_le_mul_of_nonneg_right a (sq_nonneg y),
    mul_le_mul_of_nonneg_right v (sq_nonneg (1-y)),
    sq_nonneg ((0.582*2.90^2 + 2+1.98-2.4)*y-(1.98-0.52))]

theorem middleLower (hp : 2.90 ≤ p) (hp' : p ≤ 10/3) (y : ℝ) :
    V p 0.104 - 0.192 - 8/15*(3.94-p) ≤ poly p 0.104 y 0.30 0.4 := by
  have v : 0.52 ≤ V p 0.104 := by
    unfold V
    linarith only [hp,hp',mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')]
  have tang : V p 0.104 - 0.52 ≤ 1.68509952+0.3301376*(p-2.90)-0.52 := by
    unfold V
    linarith only [sq_nonneg (p-2.90)]
  have b : (V p 0.104-0.52)^2 ≤ 0.192*(A p 0.104 + V p 0.104-2.4) := by
    have u := mul_self_le_mul_self (sub_nonneg.mpr v) tang
    unfold A V at *
    linarith only [u,hp,sq_nonneg (p-2.90)]
  have pos : 0 < A p 0.104 + V p 0.104-2.4 := by
    unfold A
    linarith only [v,sq_nonneg p]
  apply le_of_mul_le_mul_left _ pos
  unfold poly
  linarith only [b,sq_nonneg ((A p 0.104 + V p 0.104-2.4)*y-(V p 0.104-0.52))]

theorem middleBottom (h : Inputs p d H r y ρ) (hp : 2.90 ≤ p) (hp' : p ≤ 10/3)
    (hd : d ≤ 0.42) : 1.08*d^2 < 32*F p ρ + d^2*poly p 0.104 y 0.30 0.4 := by
  have hd' : 0 < d := by linarith [h.dl]
  have u := middleLower hp hp' y
  rcases le_total p 3.1 with e|e
  · have g : 1.107 - 0.865*(3.1-p) ≤ poly p 0.104 y 0.30 0.4 := by
      unfold V at u
      linarith only [u,hp,e,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr e)]
    have f : 1.36*(3.1-p)^2 ≤ 32*F p ρ := by
      have u₁ := fBound h (by norm_num) hp e
      unfold distance at u₁
      linarith only [u₁,sq_nonneg (3.1-p),mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by norm_num) hp 2) (sq_nonneg (3.1-p))]
    have q : 1.08*0.42^2 < 0.42^2*(1.107-0.865*(3.1-p)) + 1.36*(3.1-p)^2 := by
      linarith only [sq_nonneg (2*1.36*(3.1-p)-0.42^2*0.865)]
    linarith only [mul_lt_mul_of_pos_left q (pow_pos hd' 2), f,
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd'.le hd 2) (sq_nonneg (3.1-p)),
      mul_le_mul_of_nonneg_left g (sq_nonneg d)]
  · have g : 1.107 ≤ poly p 0.104 y 0.30 0.4 := by
      unfold V at u
      linarith only [u,hp',e,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hp')]
    linarith only [fNonneg h,mul_le_mul_of_nonneg_left g (sq_nonneg d),pow_pos hd' 2]

#print axioms middleBottom
#print axioms middleUpper
#print axioms middleArea
end
end Colouring.Matching
