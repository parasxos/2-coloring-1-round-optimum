module

public import SharpEulerPrice

@[expose] public section


/-! R11 and R12. Bound both charges by the same coefficient
per unit of the residual budget. -/
namespace Colouring.Continuum.Residual.Euler.Actual
variable {u z h α β s E M:ℝ} (a : Actual u z h α β s)
include a

lemma high : max 0 ((h+z)*(u+h-β)-rawEll z h β*β) ≤ rawR u z h β := by
  obtain ⟨_,hz,_,_,hp⟩ := a.hyp
  have hu := a.up
  refine max_le a.rpos.le ?_
  unfold rawEll
  rw [max_eq_right (by linarith only [hz] : h+z ≤ 2*z)]
  rcases min_choice h ((h+z)*(1-2*z/β)) with hm|hm
  · rw [hm, show (h+z)*(u+h-β)-h*β = u^2*((h/u+z/u)*(1-z/u-(β-h-z)/u)-
        h/u*b (z/u) (h/u) ((β-h-z)/u)) by rw [raw_b hu];field_simp;ring]
    exact mul_le_mul_of_nonneg_left ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_left _ _))) (sq_nonneg u)
  rw [hm, show (h+z)*(u+h-β)-(h+z)*(1-2*z/β)*β =
      u^2*((h/u+z/u)*(1-z/u-(β-h-z)/u+2*(z/u)-b (z/u) (h/u) ((β-h-z)/u))) by
        rw [raw_b hu];field_simp;ring]
  exact mul_le_mul_of_nonneg_left ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_left _ _))) (sq_nonneg u)

lemma low : z*max 0 (β-2*(h+z)+3*z*(h+z)/β)*β ≤ rawR u z h β*(u/4) := by
  obtain ⟨_,_,_,_,hp⟩ := a.hyp
  have hu := a.up
  rcases max_choice 0 (β-2*(h+z)+3*z*(h+z)/β) with hm|hm
  · rw [hm,mul_zero,zero_mul]
    exact mul_nonneg a.rpos.le (by positivity)
  rw [hm, show z*(β-2*(h+z)+3*z*(h+z)/β)*β =
      u^2*(4*(z/u)*F (z/u) (h/u) ((β-h-z)/u))*(u/4) by unfold F;field_simp;ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg u)) (by positivity)

theorem cost (he:0≤E) (hm:0≤M)
    (hw:(α-h)*β*M+rawD u z h α β s*E ≤ rawW u z h α β s) :
      rawCost u z h α β E M < rawδ u z h β := by
  have hi := sub_pos.mpr a.hyp.2.2.1
  have hb := a.hyp.2.2.2.2
  apply lt_of_mul_lt_mul_right _ (mul_pos hb hi).le
  calc
    rawCost u z h α β E M * (β*(α-h)) =
        max 0 ((h+z)*(u+h-β)-rawEll z h β*β)*((α-h)*β*M) +
        z*max 0 (β-2*(h+z)+3*z*(h+z)/β)*β*E := by
          unfold rawCost;field_simp
    _ ≤ rawR u z h β*((α-h)*β*M) + rawR u z h β*(u/4)*E :=
      add_le_add (mul_le_mul_of_nonneg_right a.high (by positivity))
        (mul_le_mul_of_nonneg_right a.low he)
    _ ≤ rawR u z h β*rawW u z h α β s := by
      rw [mul_assoc (rawR u z h β) (u/4),←mul_add]
      exact mul_le_mul_of_nonneg_left ((add_le_add le_rfl
        (mul_le_mul_of_nonneg_right a.quarter.le he)).trans hw) a.rpos.le
    _ < _ := by rw [←mul_assoc]; exact a.delta

#print axioms cost
end Colouring.Continuum.Residual.Euler.Actual
