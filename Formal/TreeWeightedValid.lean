module

public import TreeWeightedCost

@[expose] public section


/-! W15. The corrected scalar premise follows from the trace hypotheses
and the W06 comparison in the original weighted rule. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Weighted

variable {f : Rule} {c L M : I} {P : ℝ}


namespace TerminalData
variable (h : TerminalData f c L M P)
include h

lemma discrepancy :
    (data f c L M P).G =
      ∫ x in Ioo (lowerCut f) L, (c:ℝ)+(1-M)-inverseTrace f x := by
  rw [integral_sub (integrable_const _) (inverse_integrable f).integrableOn,
    setIntegral_const,smul_eq_mul,massIoo h.left,Top.G]
  simp only [data,q]
  ring

lemma cap : (data f c L M P).Y ≤ P*(data f c L M P).G := by
  rw [h.discrepancy,← integral_const_mul]
  refine setIntegral_mono_on_ae (weighted_int h.alt _).integrableOn
    (((integrable_const _).sub (inverse_integrable f)).const_mul P).integrableOn
    measurableSet_Ioo ?_
  filter_upwards [h.bound,h.bounds] with x hx hx' hy
  exact mul_le_mul_of_nonneg_right (hx hy) (sub_nonneg.mpr (hx'.1 hy.2))

lemma top_eq : (data f c L M P).top =
    upperProduct c f-upperLoss c f-upperLoss c (flipOuter f) := by
  rw [h.central,h.left_loss,h.right_loss]
  rfl

theorem valid (ht : 0 ≤ upperProduct c f-upperLoss c f-upperLoss c (flipOuter f)) :
    (data f c L M P).Valid := by
  refine ⟨sub_pos.mpr h.top,h.room,total_nonneg _,total_nonneg _,h.nonneg,clip_bound h.alt _,
    ?_,?_,h.low_layer,h.full_eq,h.cap,ht.trans_eq h.top_eq.symm⟩
  · have he : (∫ x in Ioo (lowerCut f) L, inverseTrace f x) ≤
        ∫ _ in Ioo (lowerCut f) L, (c:ℝ)+(1-M) := by
      refine setIntegral_mono_on_ae (inverse_integrable f).integrableOn (integrable_const _)
        measurableSet_Ioo ?_
      filter_upwards [h.bounds] with x hx hy
      exact hx.1 hy.2
    rw [setIntegral_const,smul_eq_mul,massIoo h.left,mul_comm] at he
    exact he
  have he : (∫ _ in Ioo (lowerCut f) L, (c:ℝ)) ≤
      ∫ x in Ioo (lowerCut f) L, inverseTrace f x := by
    refine setIntegral_mono_on_ae (integrable_const _) (inverse_integrable f).integrableOn
      measurableSet_Ioo ?_
    exact Eventually.of_forall fun _ h' => inverse_floor h.low h'.1.le
  rw [setIntegral_const,smul_eq_mul,massIoo h.left,mul_comm] at he
  exact he

theorem corrected :
    upperProduct c f-upperLoss c f-upperLoss c (flipOuter f) - (data f c L M P).old =
      2*(1-(M:ℝ))*(data f c L M P).G := by
  rw [← h.top_eq]
  exact Top.sign_difference _ h.full_eq

#print axioms valid
#print axioms corrected
end TerminalData
end Colouring.Continuum.WeightedLayer
