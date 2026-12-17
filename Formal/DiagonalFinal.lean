module

public import DiagonalCubic
public import DeleteReduction
public import SharpMargin

@[expose] public section


/-! Conditional bridge from the outputs of the two remaining classifications
to the exact optimum. The contact calculation also covers equal cuts. -/
open MeasureTheory
open scoped unitInterval
noncomputable section
namespace Colouring
open Continuum Sharp Colouring.Tree

namespace Continuum.Onset
variable {f : Continuum.Rule} {τ k : ℝ}

theorem diagonal_finish (a : Onset τ f) (he : lowerCut (flipOuter f) = lowerCut f)
    (hz : directionCost f τ = 0) (hA : area f = 0) (hB : area (flipOuter f) = 0) :
    gamma = gammaT ∧ (lowerCut f:ℝ) = (1-r)/(2-r) ∧ τ = 2/((2-r)*(1+r)) := by
  obtain ⟨_,_,hq,_,hw,_⟩ := a.cuts
  rw [he] at hw
  obtain ⟨_,_,hn,hp,_⟩ := a.penalty_bounds
  rw [hA,mul_zero] at hp
  have hj := le_antisymm hp hn
  have hb := a.bottom_eq
  have hg := a.equal_gap he
  dsimp only [directionCost] at hb hg hz
  rw [he,hA,hB,hj] at hb
  rw [hA,hB,hj] at hg
  rw [he,hA,hB,(a.contact.moments a.pos).1] at hz
  exact Diagonal.finish (by linarith only [hq,a.lt]) (by linarith only [hw])
    true_coefficient_bounds.1 (by linarith only [hb]) (by linarith only [hz]) (by linarith only [hg])

/-- The diagonal output of the absorption argument suffices, with no
shifted trial and no lower bound for a positive difference. -/
theorem of_absorption (a : Onset τ f) (hk : BinaryMinimum gamma k)
    (hb : completedIidOptimum (volume : Measure I) = binary gamma k)
    (he : lowerCut (flipOuter f) = lowerCut f)
    {R Z : ℝ} (hr : commonArea f + area (flipOuter f) ≤ R * directionCost f τ)
    (hu : directionCost f τ ≤ Z*((lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ))^2) :
    gamma = gammaT := by
  have hn : 0 ≤ directionCost f τ := le_trans
    (mul_nonneg (sub_nonneg.mpr a.lt.le) (abs_nonneg _)) (a.directional_bound hk hb)
  rw [he,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hu
  have hz := le_antisymm hu hn
  rw [hz,mul_zero] at hr
  obtain ⟨hA,hB,_⟩ := a.penalty_bounds
  have hh := a.common_area_bounds.2.2.2
  rw [he,sub_self,mul_zero] at hh
  exact (a.diagonal_finish he hz (by linarith only [hr,hh,hB,hA])
    (by linarith only [hr,hh,hA,hB])).1

end Continuum.Onset

def ContactConclusion (τ : ℝ) (f : Continuum.Rule) : Prop :=
  lowerCut (flipOuter f) = lowerCut f ∧ ∃ R Z : ℝ,
    commonArea f + area (flipOuter f) ≤ R * directionCost f τ ∧
    directionCost f τ ≤ Z*((lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ))^2

theorem exact_of_classification
    (zero : ∀ f : Continuum.Rule, Selected f → ZPlateau.t f = ZPlateau.q f)
    (contact : ∀ (k : ℝ), BinaryMinimum gamma k →
      completedIidOptimum (volume : Measure I) = binary gamma k →
      ∀ (τ : ℝ) (g : Continuum.Rule), Onset τ g → ContactConclusion τ g) : Exact := by
  obtain ⟨k,hk,_⟩ := binary_root
  obtain ⟨f,h⟩ := selected_exists
  have hb := (h.equal_binary (zero f h) hk).2.2.2
  obtain ⟨τ,g,a⟩ := onset_exists
  obtain ⟨he,_,_,hr,hu⟩ := contact k hk hb τ g a
  exact (exact_iff_gaps hk).mpr ⟨hb,a.of_absorption hk hb he hr hu⟩

end Colouring
#print axioms Colouring.Continuum.Onset.diagonal_finish
#print axioms Colouring.Continuum.Onset.of_absorption
#print axioms Colouring.exact_of_classification
