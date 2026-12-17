module

public import Mathlib

@[expose] public section


/-! The two cap reductions in alt-contact §2. The reduction in the
second variable comes first, since the first reduction uses the
bound on the second variable after its cap. -/

noncomputable section
namespace Colouring.Sharp

variable {K c h A B P Q p b U V a m : ℝ}

private theorem cap_step {x y w r : ℝ} (hk : 0 < K) (hh : 0 < h) (hy : 0 ≤ y)
    (hy' : y ≤ h) :
    K*x*y - h*(x-r)*K + min (h*(x-r)*K) w ≤ K*(r+w/(h*K))*y := by
  let z := r+w/(h*K)
  have he : h*(z-r)*K = w := by unfold z; rw [add_sub_cancel_left]; field_simp
  rcases le_total x z with hx|hx
  · have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hk.le) hy
    change _ ≤ K*z*y
    linarith only [he',min_le_left (h*(x-r)*K) w]
  · have he' := mul_le_mul_of_nonneg_left hy' (mul_nonneg hk.le (sub_nonneg.mpr hx))
    change _ ≤ K*z*y
    linarith only [he',he,min_le_right (h*(x-r)*K) w]

private theorem cap_product {C : ℝ}
    (hk : 0 < K) (hh : 0 < h) (hU : 0 ≤ U) (hU' : U ≤ h)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hc : C = max P Q/(h*K)) (hβ : b+Q*B/(h*K) ≤ h) (V : ℝ) :
    K*U*V - h*(U-p)*K + min (h*(U-p)*K) (P*a)
      - h*(V-b)*K + min (h*(V-b)*K) (Q*B) ≤
      K*(p*b+C*(a+B)*max p b+C^2*(a+B)^2/4) := by
  let y := b+Q*B/(h*K)
  have h₁ := cap_step (r := b) (x := V) (w := Q*B) hk hh hU hU'
  have hy : 0 ≤ y := add_nonneg hb (div_nonneg (mul_nonneg hQ hB) (mul_pos hh hk).le)
  have h₂ := cap_step (r := p) (x := U) (w := P*a) hk hh hy hβ
  have hc' : 0 ≤ C := by rw [hc]; exact div_nonneg (hP.trans (le_max_left _ _)) (mul_pos hh hk).le
  have hx : p + P*a/(h*K) ≤ p+C*a := by
    rw [hc,div_mul_eq_mul_div]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) ha) (mul_pos hh hk).le) _
  have hy' : y ≤ b+C*B := by
    unfold y
    rw [hc,div_mul_eq_mul_div]
    exact add_le_add_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hB) (mul_pos hh hk).le) _
  have h₃ := mul_le_mul hx hy' hy (add_nonneg hp (mul_nonneg hc' ha))
  have h₄ : (p+C*a)*(b+C*B) ≤ p*b+C*(a+B)*max p b+C^2*(a+B)^2/4 := by
    linarith only [mul_le_mul_of_nonneg_left (le_max_left p b) (mul_nonneg hc' hB),
      mul_le_mul_of_nonneg_left (le_max_right p b) (mul_nonneg hc' ha),
      mul_nonneg (sq_nonneg C) (sq_nonneg (a-B))]
  have h₅ := mul_le_mul_of_nonneg_left (h₃.trans h₄) hk.le
  unfold y at h₂ h₅
  linarith only [h₁,h₂,h₅]

private theorem tail_error (hk : 0 < K) (hh : 0 < h)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hpm : p ≤ m) (hbm : b ≤ m) :
    p*(p*B/h)+b*(b*a/h) ≤ K*(m/(h*K)*(a+B)*max p b) := by
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hpm (le_max_left p b) hp
    (hp.trans hpm)) hB
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul hbm (le_max_right p b) hb
    (hb.trans hbm)) ha
  field_simp
  linarith only [h₁,h₂]

theorem refined_reduction {L R T : ℝ}
    (hk : 0 < K) (hh : 0 < h) (hU : 0 ≤ U) (hU' : U ≤ h)
    (hp : 0 ≤ p) (hb : 0 ≤ b) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hpm : p ≤ m) (hbm : b ≤ m) (hβ : b+Q*B/(h*K) ≤ h)
    (hL : c*K*U - (p*A + (c-h)*(U-p)*K + min (h*(U-p)*K) (P*a)) ≤ L)
    (hR : h*K*V - (b*B + min (h*(V-b)*K) (Q*B)) ≤ R)
    (hT : T ≤ K*(U*V+p*(h-p)+b*(c-b))-p*(B-p*B/h)-b*(A-b*a/h)-L-R) :
    let F := (K*(c-h)-A+B)/K
    let C := max P Q/(h*K)
    let D := (max P Q+m)/(h*K)
    let r := a+B
    T/K ≤ -p^2-b^2+p*b+F*(b-p)+D*r*max p b+C^2*r^2/4 := by
  let F := (K*(c-h)-A+B)/K
  let C := max P Q/(h*K)
  let D := (max P Q+m)/(h*K)
  have h₁ := cap_product hk hh hU hU' hp hb ha hB hP hQ (show C = _ from rfl) hβ V
  have h₂ := tail_error hk hh hp hb ha hB hpm hbm
  have h₃ : K*F = K*(c-h)-A+B := mul_div_cancel₀ _ hk.ne'
  have h₄ : D = C+m/(h*K) := add_div _ _ _
  change T/K ≤ -p^2-b^2+p*b+F*(b-p)+D*(a+B)*max p b+C^2*(a+B)^2/4
  rw [div_le_iff₀ hk,h₄]
  linarith only [hL,hR,hT,h₁,h₂,congrArg (· * (b-p)) h₃]

#print axioms refined_reduction
end Colouring.Sharp
