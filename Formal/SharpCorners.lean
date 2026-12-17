module

public import Mathlib

@[expose] public section


/-!
C13. The two scalar corners after bounding the direct price integrals.
Centering the bilinear term at (h,c) separates the high region.
In the low region the product error is paid by the two positive parts.
Neither estimate changes the means in the hypotheses.
-/

noncomputable section
namespace Colouring.Sharp

def cornerScore (K c h P Q X Y p b U V A B : ℝ) :=
  U*V + p*(h-p) + b*(c-b)
    - c*U + min (c*(U-p)+p*c*X) (c*P*X)
    - h*V + min (h*(V-b)+b*h*Y) (h*Q*Y)
    - (K+P)*max (U-A) 0 - (K+Q)*max (V-B) 0

def lowCorner (c h P Q X Y p b : ℝ) :=
  P*Q*X*Y + p*b - p^2 - b^2 + p*(-(c-h)+c*X+Q*Y) + b*(c-h+h*Y+P*X)

def highCorner (c h P Q X Y A B : ℝ) :=
  (c-h)^2/4 - h*c/2 + (A-h)*(B-c) + c*P*X+h*Q*Y

private theorem price_low {c U p X : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hx : 0 ≤ X) (P : ℝ) :
    -c*U + min (c*(U-p)+p*c*X) (c*P*X) ≤ -c*p+p*c*X-c*max (U-p-P*X) 0 := by
  rcases le_total (U-p-P*X) 0 with h|h
  · rw [max_eq_right h]
    linarith only [min_le_left (c*(U-p)+p*c*X) (c*P*X)]
  · rw [max_eq_left h]
    linarith only [min_le_right (c*(U-p)+p*c*X) (c*P*X),
      mul_nonneg (mul_nonneg hp hc) hx]

private theorem mean_low {U V c h a b : ℝ} (_hu : 0 ≤ U) (hv : 0 ≤ V)
    (hu' : U ≤ h) (hv' : V ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    U*V ≤ a*b+c*max (U-a) 0+h*max (V-b) 0 := by
  let x := max (U-a) 0
  let y := max (V-b) 0
  have hx : 0 ≤ x := le_max_right _ _
  have hy : 0 ≤ y := le_max_right _ _
  have h₁ : U-x ≤ a := by linarith only [show U-a ≤ x from le_max_left _ _]
  have h₂ : V-y ≤ b := by linarith only [show V-b ≤ y from le_max_left _ _]
  have h₃ : 0 ≤ V-y := sub_nonneg.mpr (max_le (sub_le_self _ hb) hv)
  have he := mul_le_mul h₁ h₂ h₃ ha
  have hf := mul_le_mul_of_nonneg_right hv' hx
  have hg := mul_le_mul_of_nonneg_right ((sub_le_self U hx).trans hu') hy
  linarith only [he,hf,hg]

private theorem mean_high {U V K c h A B : ℝ} (ha : h ≤ A) (hb : c ≤ B)
    (hu : U ≤ K+h) (hv : V ≤ K+c) (hk : 0 ≤ K) (high : h ≤ U ∨ c ≤ V) :
    (U-h)*(V-c) ≤ (A-h)*(B-c)+K*max (U-A) 0+K*max (V-B) 0 := by
  have h₀ : 0 ≤ (A-h)*(B-c)+K*max (U-A) 0+K*max (V-B) 0 :=
    add_nonneg (add_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))
      (mul_nonneg hk (le_max_right _ _))) (mul_nonneg hk (le_max_right _ _))
  rcases le_total h U with hu'|hu'
  · rcases le_total c V with hv'|hv'
    · have he := mean_low (sub_nonneg.mpr hu') (sub_nonneg.mpr hv')
        (show U-h ≤ K by linarith) (show V-c ≤ K by linarith)
        (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
      rwa [sub_sub_sub_cancel_right,sub_sub_sub_cancel_right] at he
    · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hu') (sub_nonpos.mpr hv')).trans h₀
  · rcases high with hu''|hv'
    · rw [show U-h = 0 from sub_eq_zero.mpr (le_antisymm hu' hu''),zero_mul]
      exact h₀
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu') (sub_nonneg.mpr hv')).trans h₀

theorem two_corners {K c h P Q X Y p b U V A B : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ c) (hh : 0 ≤ h) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hp : 0 ≤ p) (hb : 0 ≤ b)
    (hu : 0 ≤ U) (hv : 0 ≤ V) (hu' : U ≤ K+h) (hv' : V ≤ K+c)
    (ha : h ≤ A) (hB : c ≤ B) :
    (U ≤ h ∧ V ≤ c ∧ cornerScore K c h P Q X Y p b U V A B ≤ lowCorner c h P Q X Y p b) ∨
    ((h ≤ U ∨ c ≤ V) ∧ cornerScore K c h P Q X Y p b U V A B ≤ highCorner c h P Q X Y A B) := by
  have h₁ := mul_nonneg hP (le_max_right (U-A) 0)
  have h₂ := mul_nonneg hQ (le_max_right (V-B) 0)
  by_cases he : h ≤ U ∨ c ≤ V
  · refine Or.inr ⟨he,?_⟩
    unfold cornerScore highCorner
    linarith only [mean_high ha hB hu' hv' hk he,h₁,h₂,sq_nonneg (h-2*p),sq_nonneg (c-2*b),
      min_le_right (c*(U-p)+p*c*X) (c*P*X),min_le_right (h*(V-b)+b*h*Y) (h*Q*Y)]
  push Not at he
  refine Or.inl ⟨he.1.le,he.2.le,?_⟩
  have hw := mean_low hu hv he.1.le he.2.le (add_nonneg hp (mul_nonneg hP hx))
    (add_nonneg hb (mul_nonneg hQ hy))
  rw [← sub_sub,← sub_sub] at hw
  unfold cornerScore lowCorner
  linarith only [hw,price_low hc hp hx (U := U) P,price_low hh hb hy (U := V) Q,
    h₁,h₂,mul_nonneg hk (le_max_right (U-A) 0),mul_nonneg hk (le_max_right (V-B) 0)]

theorem low_corner_envelope {p b c h P Q X Y : ℝ} (hp : 0 ≤ p) :
    let f := -(c-h)+c*X+Q*Y
    let j := c-h+h*Y+P*X
    lowCorner c h P Q X Y p b ≤ P*Q*X*Y+j^2/4+(max (2*f+j) 0)^2/12 := by
  let f := -(c-h)+c*X+Q*Y
  let j := c-h+h*Y+P*X
  have h₁ := sq_nonneg (2*b-p-j)
  have h₂ := sq_nonneg (3*p-max (2*f+j) 0)
  have h₃ := mul_le_mul_of_nonneg_left (le_max_left (2*f+j) 0) hp
  dsimp only [lowCorner,f,j] at h₁ h₂ h₃ ⊢
  linarith only [h₁,h₂,h₃]

#print axioms two_corners
#print axioms low_corner_envelope
end Colouring.Sharp
