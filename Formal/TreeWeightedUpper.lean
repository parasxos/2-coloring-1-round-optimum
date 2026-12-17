module

public import TreeWeightedCenter

@[expose] public section


/-! W06. Normalized top insertion with the one-at-ties convention.
This is the insertion of the residual bit alone. The parent interface
charges and transport identities must be applied separately. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree Colouring.Continuum.Action

def WeakTopFormula (τ : ℝ) (s : I) (f : Rule) : Prop :=
  Tree.actionScore τ f (Tree.top f) =
    2*τ - 2*Tree.M (event f) +
      Tree.hingeIn τ (event f) + Tree.hingeOut τ (event f) +
      upperProduct s f - upperLoss s f - upperLoss s (flipOuter f)

namespace OneAtTies
variable {f : Rule} {τ : ℝ} {s : I}

lemma outer_R (hf : Measurable f) (ha : Alternating f)
    (hr : OneAtTies τ f) :
    outer τ (hiR f) (Tree.incoming (event f)) = τ - M (event f) + correction τ f := by
  let G := Tree.incoming (event f)
  let A := hiR f
  have hm := hiR_meas hf
  have hg : Integrable G volume := by
    refine Integrable.of_bound (incoming_meas (event_meas hf)).aestronglyMeasurable 1 ?_
    filter_upwards with p
    change ‖Tree.incoming (event f) p‖ ≤ 1
    rw [Real.norm_eq_abs,Tree.incoming,abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hh : Integrable (fun p => one A p * G p) volume := by
    have he : (fun p => one A p * G p) = A.indicator G := by
      funext p; by_cases h : p ∈ A <;> simp [one,h]
    rw [he]
    exact hg.indicator hm
  let D := Aᶜ.indicator (fun p => G p - τ)
  have ih : Integrable D volume := (hg.sub (integrable_const τ)).indicator hm.compl
  have heq : outer τ A G = τ - M (event f) + ∫ p, D p := by
    have hi : (∫ p, τ - G p) = τ - M (event f) := by
      rw [integral_sub (integrable_const _) hg,integral_const,probReal_univ,one_smul,in_integral hf]
    erw [outer,← hi,← integral_const_mul,
      ← integral_sub ((one_int hm).const_mul τ) hh,
      ← integral_add ((integrable_const τ).sub hg) ih]
    apply integral_congr_ae
    filter_upwards with p
    change τ*one A p - one A p*G p = (τ-G p)+D p
    by_cases h : p ∈ A <;> simp [one,indicator,D,h]
  have hx := OneAtTies.top_inverse hf ha hr
  rw [Measure.volume_eq_prod] at hx
  rw [heq, Measure.volume_eq_prod,integral_prod _ ih,correction]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ae_of_ae_prod hx] with x hx
  let Z := {y | (outDeg f (x,y):ℝ) = 0}
  have hz : MeasurableSet Z := measurableSet_eq_fun
    ((outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id)) measurable_const
  have he : ∀ᵐ y, D (x,y) = Z.indicator (fun _ => 1-τ-inverseTrace f x) y := by
    filter_upwards [hx] with y hy
    by_cases h : y ∈ Z
    · have h' : (x,y) ∈ Aᶜ := fun e => e h
      unfold D
      rw [indicator_of_mem h,indicator_of_mem h']
      have he : G (x,y) = 1-inverseTrace f x := hy h
      rw [he,sub_right_comm]
    have h' : (x,y) ∉ Aᶜ := fun e => e h
    unfold D
    rw [indicator_of_notMem h,indicator_of_notMem h']
  rw [integral_congr_ae he,integral_indicator hz,setIntegral_const,smul_eq_mul]
  exact congrArg (· * (1-τ-inverseTrace f x)) (outBand_zero ha x)

lemma outer_L (hf : Measurable f) (ha : Alternating f)
    (hr : OneAtTies τ f) :
    outer τ (hiL f) (Tree.outgoing (event f)) =
      τ - M (event f) + correction τ (flipOuter f) := by
  have hh := OneAtTies.outer_R (flipOuter_meas hf) (flipOuter_alt ha) (OneAtTies.flip hr)
  have he : M (event (flipOuter f)) = M (event f) :=
    (reverse_moments (event_meas hf)).2.1
  rw [he] at hh
  have hs (g : Pair → ℝ) : (∫ p : Pair, g p.swap) = ∫ p, g p :=
    integral_prod_swap (μ := (volume : Measure I)) (ν := volume) _
  rw [← hh,outer,outer,← hs (one (hiR (flipOuter f))),
    ← hs (fun p => one (hiR (flipOuter f)) p * Tree.incoming (event (flipOuter f)) p)]
  rfl

lemma cost_correction (hf : Measurable f) (ha : Alternating f)
    (hr : OneAtTies τ f) (hs : (s:ℝ) = 1-τ) :
    correction τ f = hingeIn τ (event f) - upperLoss s f := by
  let A := fun x => tailWidth f x * max ((s:ℝ)-inverseTrace f x) 0
  let B := fun x => tailWidth f x * max (inverseTrace f x-(s:ℝ)) 0
  have hw : Measurable (tailWidth f) :=
    measurable_const.sub (upperTrace_mono ha).measurable.subtype_val
  have hv := (inverse_mono f).measurable
  have aux {F : I → ℝ} (hm : Measurable F) (h : ∀ i, F i ≤ 1) :
      Integrable (fun i => tailWidth f i * max (F i) 0) volume := by
    refine Integrable.of_bound (hw.mul (hm.max measurable_const)).aestronglyMeasurable 1 ?_
    filter_upwards with x
    have h₀ : 0 ≤ tailWidth f x := sub_nonneg.mpr (upperTrace f x).2.2
    have h₁ : tailWidth f x ≤ 1 := sub_le_self _ (upperTrace f x).2.1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₀ (le_max_right _ _))]
    exact (mul_le_of_le_one_left (le_max_right _ _) h₁).trans (max_le (h x) zero_le_one)
  have ia : Integrable A volume := aux (measurable_const.sub hv)
    (fun _ => (sub_le_self _ measureReal_nonneg).trans s.2.2)
  have ib : Integrable B volume := aux (hv.sub measurable_const)
    (fun _ => (sub_le_self _ s.2.1).trans measureReal_le_one)
  rw [OneAtTies.top_hinge hf ha hr,← hs]
  change correction τ f = (∫ x, A x) - ∫ x, B x
  rw [← integral_sub ia ib]
  apply integral_congr_ae
  filter_upwards with x
  unfold A B
  rw [← hs]
  rcases le_total (inverseTrace f x) (s:ℝ) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
    ring

theorem top_formula (hf : Measurable f) (ha : Alternating f)
    (hr : OneAtTies τ f) (hs : (s:ℝ) = 1-τ) : WeakTopFormula τ s f := by
  rw [WeakTopFormula,action_formula hf τ (Tree.top f) (hiL_meas hf) (hiC_meas hf) (hiR_meas hf)
    (lastL ha) (lastC ha) (lastR ha),OneAtTies.outer_L hf ha hr,OneAtTies.outer_R hf ha hr,
    OneAtTies.inner_eq hf ha hr,OneAtTies.cost_correction hf ha hr hs,
    OneAtTies.cost_correction (flipOuter_meas hf) (flipOuter_alt ha) hr.flip hs,
    show hingeIn τ (event (flipOuter f)) = hingeOut τ (event f) from reverse_hinge (event f) τ,
    ← hs,top_layer ha s]
  unfold upperProduct
  ring

#print axioms top_formula
end OneAtTies
end Colouring.Continuum
