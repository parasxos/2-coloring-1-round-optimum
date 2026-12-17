module

public import TreeStepScore

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f:Rule} {r x y : I}

open Mark (prev nextW)
variable {S T₁ T₂:Set I} {k:ℝ}

open OneFlat (restrict_mass both_cube)
open Colouring.Tree
open Large (hcube)

theorem universal {g:Rule} (a : Selected g) {F:Event} (hf:MeasurableSet F) (S : Set I) :
    volume.real S * M (F ∩ hcube S) - Tree.J (F ∩ hcube S) ≤
      ((3+Sharp.κ₀)/8) * (volume.real S)^4 := by
  let μ : Measure I := volume.restrict S
  have he : M (event g)-Tree.J (event g) = (3+Sharp.κ₀)/8 := by
    have hu := agreement_event a.meas
    rw [a.score] at hu
    change completedIidOptimum (volume : Measure I) = 1-2*M (event g)+2*Tree.J (event g) at hu
    unfold Sharp.κ₀
    linarith only [hu]
  have h₃ : law₃ μ = volume.restrict (hcube S) := by
    simp only [law₃,μ,hcube,Measure.prod_restrict,Measure.volume_eq_prod]
  have h₄ : law₄ μ = volume.restrict (S ×ˢ hcube S) := by
    rw [law₄,h₃]
    simp only [μ,Measure.prod_restrict,Measure.volume_eq_prod]
  have hu : μ.real univ = volume.real S := by unfold μ;rw [restrict_mass MeasurableSet.univ,univ_inter]
  have ht : (law₄ μ).real univ = (volume.real S)^4 := by
    rw [h₄,restrict_mass MeasurableSet.univ,univ_inter,hcube,vprod,vprod,vprod]; ring
  have hm : (law₄ μ).real (univ ×ˢ F) = volume.real S*M (F ∩ hcube S) := by
    rw [law₄,measureReal_prod_prod,hu,h₃,restrict_mass hf];rfl
  have hv : (law₄ μ).real (both F) = Tree.J (F ∩ hcube S) := by
    rw [h₄,restrict_mass (both_meas hf),Tree.J,both_cube]
  have hp := Tree.Novel.reweighted_finite a.best hf μ
  change 1*(law₄ μ).real (univ ×ˢ F)-(law₄ μ).real (both F)-
    (1*M (event g)-Tree.J (event g))*(law₄ μ).real univ≤0 at hp
  rw [hm,hv,ht,one_mul,one_mul,he] at hp
  exact sub_nonpos.mp hp

lemma at_mass {g:Rule} (a:Selected g) (hf:Measurable f) (hs:MeasurableSet S) :
    priceAt f S (volume.real S) ≤ ((3+Sharp.κ₀)/8) * (volume.real S)^4 := by
  rw [price_eq hf hs]
  exact universal a (event_meas hf) S

#print axioms at_mass

end Colouring.Continuum.Residual.Arms.Step
