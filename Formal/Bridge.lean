module

public import Colouring
public import Flin

@[expose] public section


open MeasureTheory Distributed2Coloring
open scoped unitInterval
namespace Colouring
noncomputable section

abbrev uniformScores := {p : ℝ | ∃ f : I × I × I → Bool,
  NullMeasurable f ((volume : Measure I).prod ((volume : Measure I).prod volume)) ∧
  p = agreement volume f}

private def bit : Fin 2 → Bool := fun c => decide (c = 1)
private def color : Bool → Fin 2 := fun b => if b then 1 else 0
private lemma bit_inj : Function.Injective bit := by decide
private lemma color_inj : Function.Injective color := by decide

theorem flin_scores :
    Set.range ClassicalAlgorithm.p = ENNReal.ofReal '' uniformScores := by
  ext p
  constructor
  · rintro ⟨alg, rfl⟩
    have hm := (measurable_of_finite bit).comp alg.measurable_f
    refine ⟨_, ⟨_, hm.nullMeasurable, rfl⟩, ?_⟩
    rw [agreement_eq_probability _ hm, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [Function.comp_apply, bit_inj.eq_iff]
    rfl
  · rintro ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    let g := hf.aemeasurable.mk f
    have hg : Measurable g := hf.aemeasurable.measurable_mk
    refine ⟨⟨color ∘ g, (measurable_of_finite color).comp hg⟩, ?_⟩
    have heq : agreement volume f = agreement volume g :=
      integral_congr_ae (edgeValue_congr_ae volume hf.aemeasurable.ae_eq_mk)
    rw [heq, agreement_eq_probability _ hg, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
    simp only [ClassicalAlgorithm.p, ClassicalAlgorithm.pEvent, Function.comp_apply,
      color_inj.eq_iff]
    rfl

theorem flin_optimum :
    ClassicalAlgorithm.pStar = ENNReal.ofReal (completedIidOptimum (volume : Measure I)) := by
  rw [ClassicalAlgorithm.pStar, flin_scores]
  have hb : BddBelow uniformScores := by
    refine ⟨13/54, ?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact unitInterval_rule_of_finite 7 finite_bound hf
  have hn : uniformScores.Nonempty := ⟨_, fun _ => false, measurable_const.nullMeasurable, rfl⟩
  apply le_antisymm
  · have hfin : sInf (ENNReal.ofReal '' uniformScores) ≠ ⊤ := by
      obtain ⟨p,hp⟩ := hn
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sInf_le (Set.mem_image_of_mem _ hp))
    rw [← ENNReal.ofReal_toReal hfin] -- only the left hand side
    apply ENNReal.ofReal_le_ofReal
    apply le_csInf hn
    rintro p hp
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (sInf_le (Set.mem_image_of_mem ENNReal.ofReal hp))
    have h0 : 0 ≤ p := by
      obtain ⟨f,hf,rfl⟩ := hp
      exact le_trans (by norm_num) (unitInterval_rule_of_finite 7 finite_bound hf)
    rwa [ENNReal.toReal_ofReal h0] at h
  · apply le_sInf
    rintro p ⟨q,hq,rfl⟩
    exact ENNReal.ofReal_le_ofReal (csInf_le hb hq)

theorem flin_lower_bound : ENNReal.ofReal (13/54 : ℝ) ≤ ClassicalAlgorithm.pStar := by
  rw [flin_optimum]
  exact ENNReal.ofReal_le_ofReal optimum_lower_bound
end
end Colouring
#print axioms Colouring.flin_optimum
#print axioms Colouring.flin_lower_bound
