module

public import SharpRefined

@[expose] public section


/-! Estimates of the common low area and the extra strip used
in the two finite trials. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ}

theorem Onset.common_area_bounds (o : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let A := area f
    let a := commonArea f
    0 ≤ a ∧ a ≤ (t-d)*A/(q-d) ∧ 0 ≤ A-a ∧ A-a ≤ (1-q-t)*(q-t) := by
  let s : I := ⟨1-τ,sub_nonneg.mpr o.lt.le,sub_le_self _ o.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  have hq : s < lowerCut f := o.cuts.2.2.1
  have ht : s ≤ lowerCut (flipOuter f) := o.cuts.2.2.2.1.le
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  have hl := (o.low_class hs (o.high_rectangle hs)).1
  have hi := o.inverse_widths.1
  have h₁ := traceWidth_rest o.alt hi hl hq le_rfl ht o.orient
  have h₂ : (∫ x in Ioo t q, traceWidth f x) = area f-commonArea f := by
    unfold area commonArea
    rw [← traceWidth_area o.alt hi hl hq.le le_rfl,← traceWidth_area o.alt hi hl ht o.orient,
      split_interval (traceWidth_int o.alt) ht o.orient,add_sub_cancel_left]
  rw [h₂,hs] at h₁
  have h₃ : commonArea f ≤ area f :=
    setIntegral_mono_set (width_int o.meas o.alt).integrableOn
      (Filter.Eventually.of_forall o.widths.1) (Filter.Eventually.of_forall fun _ h => lt_of_lt_of_le h o.orient)
  refine ⟨integral_nonneg o.widths.1,by unfold area at h₁ ⊢; linarith only [h₁],sub_nonneg.mpr h₃,?_⟩
  have h₄ : (∫ x in Ioo t q, traceWidth f x) ≤ ∫ _ in Ioo t q, 1-(q:ℝ)-t := by
    refine setIntegral_mono_on_ae (traceWidth_int o.alt).integrableOn (integrable_const _)
      measurableSet_Ioo ?_
    filter_upwards [hi,o.inner_caps.1] with x hx hx'
    intro h
    exact (hx h.2).symm.trans_le (hx' h.2)
  rw [h₂,setIntegral_const,smul_eq_mul,massIoo o.orient,mul_comm] at h₄
  exact h₄

#print axioms Onset.common_area_bounds
end Colouring.Continuum
