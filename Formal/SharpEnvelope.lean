module

public import SharpCorners

@[expose] public section


/-! The two scalar upper estimates and bound on clipped minima used
in the revised direction test, alt-delta §2. -/

noncomputable section
namespace Colouring.Sharp

def lowBound (K c h P Q A B : ℝ) : ℝ :=
  let D := c-h
  let C := max P Q/(h*K)
  let E := A+B
  let J₁ := D + max 1 (P/c)*E/K
  let J₂ := -D + max (2+P/c) (1+2*Q/h)*E/K
  K*(C^2*A*B+J₁^2/4+(max J₂ 0)^2/12)

def minBound (K c h P Q A B : ℝ) : ℝ :=
  let D := c-h
  let C := max P Q/(h*K)
  let E := A+B
  let J₁ := D + max 1 (P/c)*E/K
  let F := -D + max 1 (Q/h)*E/K
  (4*(J₁+max F 0)+2*(C*E))/3

variable {K c h A B P Q p b : ℝ}

private theorem cap_norm (hk : 0 < K) (hh : 0 < h) (hhc : h ≤ c)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hl : P ≤ Q) :
    P*(A/(c*K)) ≤ Q/(h*K)*A := by
  have hc := hh.trans_le hhc
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg (hP.trans hl) hA) (mul_le_mul_of_nonneg_right hl hA)
    (mul_pos hh hk) (mul_le_mul_of_nonneg_right hhc hk.le)

private theorem linear_bound (hk : 0 < K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (a b : ℝ) : a*A/K+b*B/K ≤ max a b*(A+B)/K := by
  rw [← add_div,mul_add]
  exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hA)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hB)) hk.le

private theorem low_params (hk : 0 < K) (hh : 0 < h) (hhc : h ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    let X := A/(c*K)
    let Y := B/(h*K)
    let f := -(c-h)+c*X+Q*Y
    let j := c-h+h*Y+P*X
    let C := max P Q/(h*K)
    let E := A+B
    let J₁ := c-h + max 1 (P/c)*E/K
    let J₂ := -(c-h) + max (2+P/c) (1+2*Q/h)*E/K
    let F := -(c-h) + max 1 (Q/h)*E/K
    P*Q*X*Y ≤ C^2*A*B ∧ 0 ≤ j ∧ j ≤ J₁ ∧ 2*f+j ≤ J₂ ∧ f ≤ F := by
  let X := A/(c*K)
  let Y := B/(h*K)
  let C := max P Q/(h*K)
  have hc := hh.trans_le hhc
  have hl : P*X ≤ C*A := cap_norm hk hh hhc hP hA (le_max_left _ _)
  have hr : Q*Y ≤ C*B := cap_norm hk hh le_rfl hQ hB (le_max_right _ _)
  have hj : c*X = A/K := by unfold X; field_simp
  have hf : h*Y = B/K := by unfold Y; field_simp
  have hp : P*X = P/c*A/K := by unfold X; field_simp
  have hq : Q*Y = Q/h*B/K := by unfold Y; field_simp
  have hx : 0 ≤ X := div_nonneg hA (mul_pos hc hk).le
  have hy : 0 ≤ Y := div_nonneg hB (mul_pos hh hk).le
  have h₁ := linear_bound hk hB hA 1 (P/c)
  rw [add_comm B A] at h₁
  have h₂ := linear_bound hk hA hB (2+P/c) (1+2*Q/h)
  have h₃ := linear_bound hk hA hB 1 (Q/h)
  refine ⟨?_, add_nonneg (add_nonneg (sub_nonneg.mpr hhc) (mul_nonneg hh.le hy))
    (mul_nonneg hP hx),?_,?_,?_⟩
  · have tmp := mul_le_mul hl hr (mul_nonneg hQ hy) ((mul_nonneg hP hx).trans hl)
    dsimp only [X,Y,C] at tmp ⊢
    linarith only [tmp]
  · dsimp only [X,Y] at hf hp ⊢
    simp only [div_eq_mul_inv] at hf hp h₁ ⊢
    linarith only [hf,hp,h₁]
  · dsimp only [X,Y] at hj hf hp hq ⊢
    simp only [div_eq_mul_inv] at hj hf hp hq h₂ ⊢
    linarith only [hj,hf,hp,hq,h₂]
  · dsimp only [X,Y] at hj hq ⊢
    simp only [div_eq_mul_inv] at hj hq h₃ ⊢
    linarith only [hj,hq,h₃]

private theorem max_estimate {f j F J C : ℝ} (hp : 0 ≤ p) (_hb : 0 ≤ b)
    (hc : 0 ≤ C) (hj : 0 ≤ j) (hf : f ≤ F) (hJ : j ≤ J)
    (he : 0 ≤ C^2/4+p*b-p^2-b^2+p*f+b*j) :
    max p b ≤ (4*(J+max F 0)+2*C)/3 := by
  let z := max p b
  have hz : 0 ≤ z := hp.trans (le_max_left _ _)
  have hJ' := hj.trans hJ
  have hF := le_max_right F 0
  have h₁ := (mul_le_mul_of_nonneg_left (hf.trans (le_max_left F 0)) hp).trans
    (mul_le_mul_of_nonneg_right (show p ≤ z from le_max_left _ _) hF)
  have h₂ := mul_le_mul (show b ≤ z from le_max_right _ _) hJ hj hz
  have h₃ : p*b-p^2-b^2 ≤ -3*z^2/4 := by
    unfold z
    rcases le_total p b with h|h
    · rw [max_eq_right h]
      linarith only [sq_nonneg (2*p-b)]
    · rw [max_eq_left h]
      linarith only [sq_nonneg (2*b-p)]
  change z ≤ _
  by_contra! h
  have hb' : 0 < z := by linarith only [h,hc,hJ',hF]
  have hc' : C ≤ 2*z := by linarith only [h,hc,hJ',hF]
  linarith only [he,h₁,h₂,h₃,mul_lt_mul_of_pos_left h hb',mul_le_mul_of_nonneg_right hc' hc]

theorem low_bounds (hk : 0 < K) (hh : 0 < h) (hhc : h ≤ c)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hp : 0 ≤ p) (hb : 0 ≤ b) :
    let L := lowCorner c h P Q (A/(c*K)) (B/(h*K)) p b
    K*L ≤ lowBound K c h P Q A B ∧ (0 ≤ L → max p b ≤ minBound K c h P Q A B) := by
  obtain ⟨hm,hj,hJ,h₂,hf⟩ := low_params hk hh hhc hA hB hP hQ
  constructor
  · unfold lowBound
    apply mul_le_mul_of_nonneg_left _ hk.le
    refine (low_corner_envelope hp).trans ?_
    have h₁' := pow_le_pow_left₀ hj hJ 2
    have h₂' := pow_le_pow_left₀ (le_max_right _ (0:ℝ)) (max_le_max h₂ (le_refl 0)) 2
    linarith only [hm,h₁',h₂']
  · let C := max P Q/(h*K)
    have hc : 0 ≤ C := div_nonneg (hP.trans (le_max_left _ _)) (mul_pos hh hk).le
    intro he
    apply max_estimate hp hb (mul_nonneg hc (add_nonneg hA hB)) hj hf hJ
    have h' := mul_nonneg (sq_nonneg C) (sq_nonneg (A-B))
    unfold lowCorner at he
    dsimp only [C] at h' ⊢
    linarith only [h',hm,he]

#print axioms low_bounds
end Colouring.Sharp
