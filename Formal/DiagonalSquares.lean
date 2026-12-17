module

public import DiagonalFinal

@[expose] public section


/-! A direct sum of squares for the complementary-child comparison,
and a counterexample to extending universal support to negative prices. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

theorem negative_counterexample :
    8*gamma*(-1)^4 < gainAt (-1) ∅ := by
  have hm : M ∅ = 0 := measureReal_empty
  have hj : J ∅ = 0 := by simp [J,both]
  rw [gainAt,hm,hj]
  linarith only [true_coefficient_bounds.2]

namespace Diagonal

set_option maxHeartbeats 800000 in
lemma squares (τ w G : ℝ) :
    let d := 1-τ
    let K := 2*(1-w)-τ
    48*τ^2*(contactGap G d w - 8*(G-gammaT)*(τ^4-K^4)) =
    (τ^2-K^2)*(K-r*τ)^2*(3*τ^2-2*r*K*τ-K^2) +
      (2*d*τ-K*(τ-K))^2*((τ-K)*(3*τ+K)+4*d*τ) := by
  dsimp only [contactGap]
  rw [gamma_eq,sub_sub_cancel]
  linear_combination 2*(τ^2-(2*(1-w)-τ)^2)*(2*(1-w)-τ)*τ^3*r_eq

lemma lower {τ w : ℝ} (ht : 0 < τ) (hd : τ ≤ 1) (hw : 1-τ < w) (hu : 2*w < 1) :
    let K := 2*(1-w)-τ
    8*(gamma-gammaT)*(τ^4-K^4) ≤ contactGap gamma (1-τ) w := by
  let K := 2*(1-w)-τ
  have hk : 0 < K := by unfold K; linarith
  have hkt : K < τ := by unfold K; linarith
  have h₁ : 0 ≤ τ^2-K^2 := sub_nonneg.mpr (pow_le_pow_left₀ hk.le hkt.le 2)
  have h₂ : 0 ≤ 3*τ^2-2*r*K*τ-K^2 := by
    have hr : r ≤ 1 := by linarith [r_bounds.2]
    have h : r*K*τ ≤ 1*τ*τ :=
      mul_le_mul_of_nonneg_right (mul_le_mul hr hkt.le hk.le zero_le_one) ht.le
    linarith only [h,h₁]
  have h₃ : 0 ≤ (τ-K)*(3*τ+K)+4*(1-τ)*τ :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hkt.le) (by positivity))
      (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hd)) ht.le)
  intro k
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < 48*τ^2 by positivity)
  rw [squares]
  exact add_nonneg (mul_nonneg (mul_nonneg h₁ (sq_nonneg _)) h₂)
    (mul_nonneg (sq_nonneg _) h₃)

end Diagonal

theorem Onset.zero_widths {τ : ℝ} {f : Rule} (a : Onset τ f)
    (he : lowerCut (flipOuter f) = lowerCut f)
    (hA : area f = 0) (hB : area (flipOuter f) = 0) : gamma = gammaT := by
  obtain ⟨_,_,hq,_,hw,_⟩ := a.cuts
  rw [he] at hw
  obtain ⟨_,_,hn,hp,_⟩ := a.penalty_bounds
  rw [hA,mul_zero] at hp
  have hg := a.equal_gap he
  dsimp only at hg
  rw [hA,hB,le_antisymm hp hn,mul_zero,mul_zero,add_zero] at hg
  have hl := Diagonal.lower a.pos a.lt.le hq (by linarith only [hw])
  have hk : 0 < 2*(1-(lowerCut f:ℝ))-τ := by linarith only [hw,a.lt]
  have h₁ : 0 < τ^4-(2*(1-(lowerCut f:ℝ))-τ)^4 :=
    sub_pos.mpr (pow_lt_pow_left₀ (by linarith only [hq]) hk.le (by decide))
  exact le_antisymm (le_of_not_gt fun h => (mul_pos (mul_pos (by norm_num)
    (sub_pos.mpr h)) h₁).not_ge (hl.trans hg)) true_coefficient_bounds.1

end Colouring.Continuum
#print axioms Colouring.Continuum.negative_counterexample
#print axioms Colouring.Continuum.Onset.zero_widths
