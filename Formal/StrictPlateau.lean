module

public import StrictPlateauSum

@[expose] public section


/-!
Z07 through Z09. Joint plateau localization and deficit for actual
minimum-mean, oriented, compressed unrestricted optimizers.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Selected
open ZPlateau

variable {f : Rule}

theorem plateau (h : Selected f) :
    Sharp.Plateau (q f) (t f) (u f) (E f) (D f) (s f) := by
  obtain ⟨d₀,_,e₀,_,s₀,s₁,_⟩ := ZPlateau.shape h
  have ht := tpos h
  have hq := qpos h
  have hu := upos h
  refine ⟨ht,(qt h).2.1,hu,by unfold u; ring,s₀,s₁,e₀,d₀,
    (score_bound h).1,(score_bound h).2,upper h ?_⟩
  rw [Sharp.ratio,← mul_div_assoc,le_div_iff₀ (lt_min ht hu),mul_comm (u f)]
  exact mul_le_mul (le_max_left _ _) (min_le_right _ _) (lt_min ht hu).le
    (hq.le.trans (le_max_left _ _))

theorem deficit (h : Selected f) :
    Sharp.κ₀ ≤ u f*((q f+t f)^2/4-(e f-d f-(q f-t f)/2)^2-e f*d f) -
      (scale f-j f)/10 := by
  rw [e_eq h,d_eq h,← (ZPlateau.shape h).2.2.2.2.2.2,← mul_one_sub]
  exact h.plateau.deficit

theorem cuts (h : Selected f) :
    Sharp.κ₀ ≤ u f*(1-u f)^2/4 ∧ u f*(1-u f)^2/4 ≤ 1/27 ∧
    0.254 < u f ∧ u f < 0.42 ∧ 0.29 < (q f+t f)/2 ∧ (q f+t f)/2 < 0.373 :=
  h.plateau.localization

#print axioms plateau
#print axioms deficit
#print axioms cuts
end Colouring.Continuum.Selected
