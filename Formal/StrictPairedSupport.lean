module

public import StrictFlatPair

@[expose] public section


/-! A15. Restrict the original optimizer to any measurable set of ranks, retaining the exact optimum coefficient. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip Large Colouring.Tree
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


lemma both_cube (F : Event) (S : Set I) :
    both (F ∩ hcube S) = both F ∩ (S ×ˢ hcube S) := by
  ext v
  simp only [both,mem_inter_iff,hcube,mem_prod,mem_preimage,Tree.left]
  tauto

lemma restrict_mass {α : Type} [MeasureSpace α] {F S : Set α} (hf : MeasurableSet F) :
    (volume.restrict S).real F = volume.real (F ∩ S) := by
  rw [measureReal_def,Measure.restrict_apply hf,measureReal_def]

theorem band_support (a : Selected g) (S : Set I) :
    volume.real S * M (event g ∩ hcube S) - J (event g ∩ hcube S) ≤
      ((3+Sharp.κ₀)/8) * (volume.real S)^4 := by
  let μ : Measure I := volume.restrict S
  let F := event g
  have hf : MeasurableSet F := event_meas a.meas
  have hp := a.best.finite hf μ
  have hi : Integrable ((univ ×ˢ F).indicator (1 : Tree.Quad → ℝ)) (law₄ μ) :=
    (integrable_const 1).indicator (MeasurableSet.univ.prod hf)
  have hj : Integrable ((both F).indicator (1 : Tree.Quad → ℝ)) (law₄ μ) :=
    (integrable_const 1).indicator (both_meas hf)
  have he : M F-J F = (3+Sharp.κ₀)/8 := by
    have hu := agreement_event a.meas
    rw [a.score] at hu
    change completedIidOptimum (volume : Measure I) = 1-2*M F+2*J F at hu
    unfold Sharp.κ₀
    linarith only [hu]
  unfold Tree.payoff at hp
  simp only [show (1:ℝ)*M (event g)-J (event g) = (3+Sharp.κ₀)/8 by rw [one_mul];exact he] at hp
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
  have hv : (law₄ μ).real (both F) = J (F ∩ hcube S) := by
    rw [h₄,restrict_mass (both_meas hf),Tree.J,both_cube]
  erw [integral_sub ((hi.const_mul 1).sub hj) (integrable_const _),
    integral_sub (hi.const_mul 1) hj,integral_const_mul,integral_indicator_one (MeasurableSet.univ.prod hf),
    integral_indicator_one (both_meas hf),integral_const,smul_eq_mul,ht,hm,hv,one_mul] at hp
  exact le_trans (sub_nonpos.mp hp) (le_of_eq (mul_comm _ _))

#print axioms band_support

end Colouring.Continuum.OneFlat
