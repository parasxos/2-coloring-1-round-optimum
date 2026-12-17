module

public import SharpStep

@[expose] public section


/-! The final price shift and reset in alt-delta §4. The reset
inequality is a named predicate so that the finite-variation input
remains explicit. -/

noncomputable section
namespace Colouring.Sharp

def resetPrice (τ d q t c h X γ : ℝ) :=
  let α := (q-t)/2
  let u := 1-q-t
  τ*d+c*h-(q*(1-q)+t*(1-t)-X-q*t)/2+12*γ*τ^2
    +(τ/3-u/2+4*γ*τ)*α+(1/6+γ/2)*α^2

def resetMargin (τ d q t c h X γ R Z Λ : ℝ) :=
  let D := q-t
  let L₂ := Λ*(R*Z*D)^2
  let N₁ := 25*L₂+48*γ*τ^2/25
  t*h*(1/2-(1/d+R)*Z)-L₂-(resetPrice τ d q t c h X γ+N₁)/4

def ResetTrial (τ d q t c h X₁ γ L₀ M m mg δ : ℝ) : Prop :=
  let D := q-t
  let u := 1-q-t
  let α := D/2
  let ρ := (1:ℝ)/2
  let U := q*(1-q)-X₁
  let W := t*(1-t);
  -L₀ + (M+ρ*(mg-m))*α
    -(τ*d+c*h-ρ*(U+W-q*t)+48*γ*τ^2*ρ^2)*α^2
    +(-τ/3+ρ*u-32*γ*τ*ρ^3)*α^3-(ρ/3+8*γ*ρ^4)*α^4
    +(t+α)*(h+ρ*α)*max (α*D-δ) 0 ≤ 0

variable {τ γ m mg jg L₀ L₂ ξ d q t c h X X₁ M δ R Z Λ D : ℝ}

theorem shift_price (hγ : 0 ≤ γ) (hξ : 0 < ξ) (hτ : ξ < τ)
    (hm : m = 1/3+32*γ*τ^3)
    (hl : 8*γ*τ^4-L₀ ≤ τ*(mg-1/3)-jg)
    (hs : (τ-ξ)*(mg-1/3)-jg ≤ 8*γ*(τ-ξ)^4) :
    ξ*(m-mg) ≤ L₀+48*γ*τ^2*ξ^2 := by
  rw [hm]
  linarith only [hl,hs,mul_nonneg (mul_nonneg hγ (pow_nonneg hξ.le 3))
    (show 0 ≤ 4*τ-ξ by linarith only [hτ,hξ])]

theorem mean_shift (hγ : 0 ≤ γ) (hd : 0 < D) (hτ : D/25 < τ)
    (hm : m = 1/3+32*γ*τ^3)
    (hl : 8*γ*τ^4-L₀ ≤ τ*(mg-1/3)-jg)
    (hs : (τ-D/25)*(mg-1/3)-jg ≤ 8*γ*(τ-D/25)^4)
    (hL : L₀ ≤ L₂*D^2) :
    m-mg ≤ (25*L₂+48*γ*τ^2/25)*D := by
  have he := shift_price hγ (by positivity : 0 < D/25) hτ hm hl hs
  apply le_of_mul_le_mul_left _ hd
  linarith only [he,hL]

private theorem reset_reward {z : ℝ} (hd : 0 < D) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hδ : δ ≤ z*D^2) :
    t*h*(1/2-z)*D^2 ≤ (t+D/2)*(h+1/2*(D/2))*max (D/2*D-δ) 0 := by
  have h₁ : t*h ≤ (t+D/2)*(h+1/2*(D/2)) :=
    mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
      hh (by positivity)
  have h₂ : (1/2-z)*D^2 ≤ max (D/2*D-δ) 0 := by
    linarith only [hδ,le_max_left (D/2*D-δ) 0]
  exact ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h₂ (mul_nonneg ht hh))).trans
    (mul_le_mul_of_nonneg_right h₁ (le_max_right _ _))

theorem reset_bound (hD : 0 < q-t) (ht : 0 ≤ t) (hh : 0 ≤ h) (hM : 0 ≤ M) (hx : X₁ ≤ X)
    (hl : L₀ ≤ Λ*(R*Z*(q-t))^2*(q-t)^2)
    (hm : m-mg ≤ (25*(Λ*(R*Z*(q-t))^2)+48*γ*τ^2/25)*(q-t))
    (hδ : δ ≤ (1/d+R)*Z*(q-t)^2)
    (he : ResetTrial τ d q t c h X₁ γ L₀ M m mg δ) :
    resetMargin τ d q t c h X γ R Z Λ ≤ 0 := by
  have h₁ := reset_reward hD hh ht hδ
  have h₂ := mul_le_mul_of_nonneg_right hm hD.le
  have h₃ := mul_le_mul_of_nonneg_right hx (sq_nonneg (q-t))
  have h₄ := mul_nonneg hM hD.le
  apply le_of_mul_le_mul_right _ (pow_pos hD 2)
  dsimp only [ResetTrial,resetMargin,resetPrice] at he ⊢
  linarith only [h₁,h₂,h₃,h₄,hl,he]

#print axioms shift_price
#print axioms reset_bound
end Colouring.Sharp
