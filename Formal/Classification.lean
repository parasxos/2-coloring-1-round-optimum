module

public import TreeContactProjection
public import DiagonalSquares
public import UnequalLaw

@[expose] public section


/-! Sufficient remaining hypotheses in the actual algorithm model.
No binary or contact hypothesis is part of Exact. -/

open MeasureTheory Distributed2Coloring
open scoped unitInterval
noncomputable section
namespace Colouring
open Continuum

def ContactCover : Prop := ∀ w D d A B T γ r, ¬ Sharp.BadContact w D d A B T γ r

def SplitWitness : Prop :=
  ∃ f : Continuum.Rule, Selected f ∧ ZPlateau.t f = ZPlateau.q f

theorem exact_of_cover (h₁ : SplitWitness) (h₂ : ContactCover) : Exact := by
  obtain ⟨f,h,he⟩ := h₁
  obtain ⟨k,hk,_⟩ := binary_root
  have hb := (h.equal_binary he hk).2.2.2
  obtain ⟨τ,g,a⟩ := onset_exists
  obtain ⟨hd,_,_,hr,hu⟩ := contact_of_cover h₂ k hk hb τ g a
  exact (exact_iff_gaps hk).mpr ⟨hb,a.of_absorption hk hb hd hr hu⟩

theorem unrestricted_of_cover (h₁ : SplitWitness) (h₂ : ContactCover)
    {x k : ℝ} (p : Parameters x k) :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (P k) ∧ IsLeast uniformScores (P k) :=
  ⟨(exact_consequences (exact_of_cover h₁ h₂) p).2,exact_of_cover h₁ h₂ x k p⟩

end Colouring
#print axioms Colouring.exact_of_cover
#print axioms Colouring.unrestricted_of_cover
