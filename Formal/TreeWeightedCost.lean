module

public import TreeWeightedCentral

@[expose] public section


/-! W15. Recover both exterior costs, including the signed discrepancy
on the interval from q to L. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Weighted

variable {f : Rule} {c L M : I} {P : ℝ}


lemma cost_local (h : ∀ᵐ z, L<z → upperTrace f z = 1) (c : I) :
    upperLoss c f = ∫ x in Ioo (lowerCut f) L, inverseCost c f x := by
  rw [← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [h,volume.ae_ne (lowerCut f),volume.ae_ne L] with x hx hn hn'
  change inverseCost c f x = _
  rcases hn.lt_or_gt with h₁|h₁
  · rw [indicator_of_notMem (show x∉Ioo (lowerCut f) L from fun h => h₁.not_gt h.1),
      inverseCost,show inverseTrace f x=0 from inverse_zero h₁,max_eq_right (sub_nonpos.mpr c.2.1),
      mul_zero]
  rcases hn'.lt_or_gt with h₂|h₂
  · exact (indicator_of_mem (show x∈Ioo (lowerCut f) L from ⟨h₁,h₂⟩) _).symm
  rw [indicator_of_notMem (show x∉Ioo (lowerCut f) L from fun h => h₂.not_gt h.2),
    inverseCost,tailWidth,hx h₂,show ((1:I):ℝ)=1 from rfl,sub_self,zero_mul]

lemma weighted_int (ha : Alternating f) (r : ℝ) :
    Integrable (fun x => tailWidth f x*(r-inverseTrace f x)) volume :=
  ((integrable_const r).sub (inverse_integrable f)).bdd_mul (c:=1)
    (tailWidth_meas ha).aestronglyMeasurable (by
      filter_upwards with x
      rw [Real.norm_eq_abs,abs_of_nonneg (tailWidth_box _ _).1]
      exact (tailWidth_box _ _).2)

namespace TerminalData
variable (h : TerminalData f c L M P)
include h

theorem left_loss : upperLoss c f = (data f c L M P).leftCost := by
  rw [cost_local (L:=L) (h.bounds.mono fun _ hx hi => (hx.2 hi).2) c,Top.leftCost]
  simp only [data]
  rw [← integral_const_mul,← integral_sub ((tailWidth_int h.alt).integrableOn.const_mul _)
    (weighted_int h.alt _).integrableOn]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  rw [inverseCost,max_eq_left (sub_nonneg.mpr (inverse_floor h.low hx.1.le))]
  ring

lemma dual_layer : (∫ x in Ioo (lowerCut (flipOuter f)) M, inverseTrace (flipOuter f) x) =
    t f*((M:ℝ)-t f)-total (flipOuter f) := by
  have he : clip (flipOuter f) M = total (flipOuter f) := by
    apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [h.short] with x hx hy
    exact min_eq_left (sub_le_sub_right (show (upperTrace (flipOuter f) x:ℝ) ≤ M from
      hx (lt_of_lt_of_le hy h.right)) _)
  rw [← he]
  apply layer (flipOuter_alt h.alt) h.right
  filter_upwards with x hx
  rw [q,← massIio (lowerCut (flipOuter f))]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h.band,h.full,volume.ae_ne M,volume.ae_ne (lowerCut (flipOuter f))]
    with z hz hz' hn hn' he'
  change upperTrace (flipOuter f) z ≤ x at he'
  rcases hn'.lt_or_gt with h₁|h₁
  · exact h₁
  rcases hn.lt_or_gt with h₂|h₂
  · exact (hx.not_ge ((hz ⟨h₁,h₂⟩).symm.trans_le he')).elim
  exact (hx.not_ge (M.2.2.trans ((hz' h₂).symm.trans_le he'))).elim

theorem right_loss : upperLoss c (flipOuter f) = (data f c L M P).rightCost := by
  rw [cost_local h.full c]
  have he : (∫ x in Ioo (lowerCut (flipOuter f)) M, inverseCost c (flipOuter f) x) =
      ∫ x in Ioo (lowerCut (flipOuter f)) M,
        (1-(M:ℝ))*(inverseTrace (flipOuter f) x-(c:ℝ)) := by
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [h.band] with x hx h'
    rw [inverseCost,max_eq_left (sub_nonneg.mpr (inverse_floor h.low' h'.1.le)),
      tailWidth,hx h']
  rw [he,integral_const_mul,integral_sub (inverse_integrable _).integrableOn (integrable_const _),
    h.dual_layer,setIntegral_const,smul_eq_mul,massIoo h.right,Top.rightCost]
  simp only [data,Top.f,Top.p,t,q]
  ring

#print axioms left_loss
#print axioms right_loss
end TerminalData
end Colouring.Continuum.WeightedLayer
