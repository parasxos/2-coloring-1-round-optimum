module

public import Mathlib

@[expose] public section


/-!
Scalar transfer at a first quartic contact. See reports/joint-ref-first.md §S7.
All moment and feasibility assumptions are explicit. In particular these
results do not prove existence of a contact or of a binary optimizer.
-/
namespace Colouring.Sharp
noncomputable section

open Set Filter Topology

/-- Supporting quartic touches the affine gain of this particular rule. -/
def Contact (γ τ m a : ℝ) : Prop :=
  τ*(m-1/3)-a = 8*γ*τ^4 ∧
  ∀ x : ℝ, 0 < x → x*(m-1/3)-a ≤ 8*γ*x^4

/-- Tangency uses the optimizer's own affine function. A derivative
of the supremum of all such functions is unnecessary. -/
theorem Contact.moments {γ τ m a : ℝ} (h : Contact γ τ m a) (ht : 0 < τ) :
    m = 1/3+32*γ*τ^3 ∧ a = 24*γ*τ^4 ∧ 3*τ*m-4*a = τ := by
  let f := fun x : ℝ => 8*γ*x^4 - (x*(m-1/3)-a)
  have he : f τ = 0 := sub_eq_zero.mpr h.1.symm
  have hmin : IsLocalMin f τ := by
    filter_upwards [lt_mem_nhds ht] with x hx
    rw [he]
    exact sub_nonneg.mpr (h.2 x hx)
  have hd : HasDerivAt f (8*γ*(4*τ^3*1) - (1*(m-1/3)-0)) τ :=
    (((hasDerivAt_id' τ).pow 4).const_mul (8*γ)).sub
      (((hasDerivAt_id' τ).mul_const (m-1/3)).sub (hasDerivAt_const τ a))
  have hm : m = 1/3+32*γ*τ^3 := by linarith [hmin.hasDerivAt_eq_zero hd]
  refine ⟨hm, ?_, ?_⟩ <;> linarith [h.1, congrArg (τ * ·) hm]

/-- Binary agreement with the optimal large-child quartic coefficient. -/
def binary (γ u : ℝ) : ℝ :=
  1/4-u/12+u^2/4-u^3/4+(1/6-16*γ)*u^4

/-- Trial agreement from the four-block count, before expansion.
The retained length is b, the displacement is D, and H is the larger hinge. -/
def asymmetric (u b m a H D : ℝ) : ℝ :=
  let w := (1-u)/2
  let q := w+D/2
  let t := w-D/2
  let s := 1-q
  let M := (s^3-b^3)/3+b^3*m
  let C := b^4*a
  let HG := (s^3-b^3)/3-u*(s^2-b^2)/2+b^3*H
  1-2*(t*(1-t)*q^2+q*s+q*s^3+(u-D)*M-C+q*D^2*s+D*HG)

theorem displacement {γ τ u b m a : ℝ} (H D : ℝ)
    (hb : b*τ = u) (ht : τ*(m-1/3)-a = 8*γ*τ^4) :
    asymmetric u b m a H D = binary γ u -
      2*D*(b^3*(τ/2-m+H) - D*u*(1+u)/8 + 7*u*D^2/12 - 3*D^3/8) := by
  unfold asymmetric binary
  dsimp
  rw [← hb]
  linarith only [congrArg (b^4 * ·) ht]

/-- A positive directional excess gives a strict improvement, even
without a uniform lower bound on that excess. -/
theorem strict_transfer {γ τ u b m a H : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hb : b*τ = u) (hb' : 0 < b) (hb'' : b < 1/2)
    (ht : τ*(m-1/3)-a = 8*γ*τ^4) (hgap : 0 < τ/2-m+H) :
    ∃ D, 0 < D ∧ D ≤ u ∧ b < 1-((1-u)/2+D/2) ∧ asymmetric u b m a H D < binary γ u := by
  let G := b^3*(τ/2-m+H)
  have hG : 0 < G := mul_pos (pow_pos hb' 3) hgap
  let D := min G u
  have hD : 0 < D := lt_min hG hu
  have hDu : D ≤ u := min_le_right _ _
  have hDG : D ≤ G := min_le_left _ _
  refine ⟨D,hD,hDu,by linarith,?_⟩
  rw [displacement H D hb ht]
  apply sub_lt_self
  refine mul_pos (by positivity) ?_
  have h1 : D*u*(1+u) ≤ D*2 := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ 2-u*(1+u)) hD.le]
  have h2 : D^3 ≤ D := by nlinarith [mul_nonneg (by nlinarith : 0 ≤ 1-D^2) hD.le]
  change 0 < G - D*u*(1+u)/8 + 7*u*D^2/12 - 3*D^3/8
  linarith [mul_nonneg hu.le (sq_nonneg D)]

/-- The trial-score comparison is the remaining functional premise.
A binary optimizer at price zero rules out positive excess at contact. -/
theorem binary_hinge_bound {γ τ u b m a H : ℝ}
    (hu : 0 < u) (hu' : u < 1) (hb : b*τ = u) (hb' : 0 < b) (hb'' : b < 1/2)
    (ht : τ*(m-1/3)-a = 8*γ*τ^4)
    (htrial : ∀ D, 0 < D → D ≤ u → b < 1-((1-u)/2+D/2) →
      binary γ u ≤ asymmetric u b m a H D) : H ≤ m - τ/2 := by
  by_contra! h
  obtain ⟨D,hD,hDu,hbD,he⟩ := strict_transfer (H := H) hu hu' hb hb' hb'' ht (by linarith)
  exact (htrial D hD hDu hbD).not_gt he

/-- Substitution of the stationary equation, independent of how the
coefficient is identified. -/
theorem stationary_binary {γ u : ℝ}
    (h : (8-768*γ)*u^3-9*u^2+6*u-1 = 0) :
    binary γ u = 1/4-u*(1-u)^2/16 := by
  unfold binary
  linarith only [congrArg (u * ·) h]

end
end Colouring.Sharp
