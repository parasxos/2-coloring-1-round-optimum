module

public import TreeTopCenter
public import SharpLayer

@[expose] public section


/-!
C06. Signed top insertion and the two-hinge identity. No vanishing
of the upper plateau is assumed. The two negative terms remain explicit.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree
open Colouring.Continuum.Action

variable {f : Rule} {τ : ℝ} {s : I}

def upperLoss (s : I) (f : Rule) :=
  ∫ x, tailWidth f x * max (inverseTrace f x - (s:ℝ)) 0

def upperProduct (s : I) (f : Rule) :=
  ∫ x in Ioi s, tailWidth f x * tailWidth (flipOuter f) (reflectAbove s x)

lemma inverse_mono (f : Rule) : Monotone (inverseTrace f) :=
  fun _ _ h => measureReal_mono (fun _ hx => le_trans hx h)

lemma cost_correction (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) (hs : (s:ℝ) = 1-τ) :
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
  rw [top_hinge hf ha hr,← hs]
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

theorem upper_identity (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) (hs : (s:ℝ) = 1-τ)
    (ho : Best τ (event f)) :
    3*τ*M (event f) - 4*J (event f) =
      2*τ - 2*M (event f) + upperProduct s f + correction τ f + correction τ (flipOuter f) := by
  have h := (ho.endpoints hf ha).2
  rw [action_formula hf τ (Tree.top f) (hiL_meas hf) (hiC_meas hf) (hiR_meas hf)
    (lastL ha) (lastC ha) (lastR ha),outer_L hf ha hr,outer_R hf ha hr,inner_eq hf ha hr,
    ← hs,top_layer ha s] at h
  unfold upperProduct
  linarith only [h]

theorem Onset.two_hinges (a : Onset τ f) (hs : (s:ℝ) = 1-τ) :
    2*M (event f) - τ - hingeIn τ (event f) - hingeOut τ (event f) =
      upperProduct s f - upperLoss s f - upperLoss s (flipOuter f) := by
  have h := upper_identity a.meas a.alt a.response hs a.best
  rw [(a.contact.moments a.pos).2.2,cost_correction a.meas a.alt a.response hs,
    cost_correction (flipOuter_meas a.meas) (flipOuter_alt a.alt)
      (flipOuter_response a.response) hs,
    show hingeIn τ (event (flipOuter f)) = hingeOut τ (event f) from reverse_hinge (event f) τ] at h
  linarith only [h]

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.two_hinges
