module

public import Mathlib

@[expose] public section


/-! The last two clipped minima in the refined estimate of alt-contact §2.
For an upper estimate, the coefficient of their difference can always
be aligned with the larger minimum. -/

noncomputable section
namespace Colouring.Sharp

private theorem ordered_square {p b F r C D : ℝ} (hp : 0 ≤ p) (h : p ≤ b) :
    -p^2-b^2+p*b+F*(b-p)+D*r*b+C^2*r^2/4 ≤
      F^2/4+|F| *D*r/2+(D^2/3+C^2/4)*r^2 := by
  have he := mul_le_mul_of_nonneg_right (le_abs_self F) (sub_nonneg.mpr h)
  have he' := mul_nonneg (abs_nonneg F) hp
  have h₁ := sq_nonneg (2*b-p- |F|-D*r)
  have h₂ := sq_nonneg (3*p-D*r)
  linarith only [he,he',h₁,h₂,sq_abs F]

theorem final_square {p b F r C D : ℝ} (hp : 0 ≤ p) (hb : 0 ≤ b) (_hr : 0 ≤ r) (_hd : 0 ≤ D) :
    -p^2-b^2+p*b+F*(b-p)+D*r*max p b+C^2*r^2/4 ≤
      F^2/4+|F| *D*r/2+(D^2/3+C^2/4)*r^2 := by
  rcases le_total p b with h|h
  · rw [max_eq_right h]
    exact ordered_square hp h
  · rw [max_eq_left h]
    have he := ordered_square (F := -F) (r := r) (C := C) (D := D) hb h
    rw [abs_neg] at he
    linarith only [he]

#print axioms final_square
end Colouring.Sharp
