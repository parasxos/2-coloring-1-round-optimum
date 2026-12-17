module

public import TreeWeightedSlots
public import TreeWeightedBridge

@[expose] public section


/-! W06. Move mass from the last strip to the initial class. Retain
the interface derivative caused by changing c itself in addition to
the changes in the first and second rank laws. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree
open Collapse (Bounded)

variable {f : Rule} {g : I → ℝ} {a z c τ : ℝ}

open Colouring.Weighted

variable {r : I} {d : Parent} {b : ℝ}

lemma clone_int (hf : Measurable f) (τ : ℝ) : Integrable (clone τ (event f)) volume := by
  have hi : Integrable (fun y => ∑ i : Fin 3, slot (meanField (event f)) i.succ y) volume :=
    integrable_finsetSum _ fun i _ => slot_int (mean_bd hf).int _
  have hx : Integrable (fun y => ∑ i : Fin 4, slot (jointField (event f)) i y) volume :=
    integrable_finsetSum _ fun i _ => slot_int (joint_bd hf).int _
  exact (hi.const_mul τ).sub hx

lemma stationary_low (hf : Measurable f) (hs : Stationary f τ a z c b)
    (hc : 0<c) (he : a*(r:ℝ)=c) :
    a^4*(c⁻¹*(∫ i in Iio r, clone τ (event f) i))+
    c*(a*(∫ i, lawLow r c i*premium f a z 1 i))=b := by
  have h₀ : (∫ i, lawLow r c i*premium f a z 1 i) =
      c⁻¹*(∫ i in Iio r, premium f a z 1 i) := by
    rw [← integral_indicator measurableSet_Iio,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with i
    by_cases h : i∈Iio r <;> simp [lawLow,h]
  have h₁ : (∫ i in Iio r, a^3*clone τ (event f) i+c*premium f a z 1 i) =
      ∫ _ in Iio r, b := by
    apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [show ∀ᵐ i, a^3*actionScore τ f (actions f i)+premium f a z c i=b from hs]
      with i hi _
    rw [score_eq] at hi
    rw [← hi]
    unfold premium
    ring
  rw [integral_add ((clone_int hf τ).const_mul _).integrableOn
    ((bcharges hf a z 1).int.const_mul _).integrableOn,integral_const_mul,
    integral_const_mul,setIntegral_const,smul_eq_mul,massIio] at h₁
  rw [h₀]
  field_simp
  linarith only [congrArg (a*·) h₁,congrArg (·*b) he]

def moved (f : Rule) (τ a z c : ℝ) (r : I) (x : ℝ) :=
  a^4*residual f τ (weight (lawLow r c) x) +
  charges f a z (c+x) (weight (lawLow r c) x)

theorem moved_deriv (hf : Measurable f) (hs : Stationary f τ a z c b)
    (hc : 0<c) (he : a*(r:ℝ)=c) :
    HasDerivAt (moved f τ a z c r)
      (b+a^2*z*volume.real (selected f)+a*z^2*q f) 0 := by
  have heq : moved f τ a z c r = fun x =>
      a^4*residual f τ (weight (lawLow r c) x) +
      (c+x)*charges f a z 1 (weight (lawLow r c) x) := by
    funext x;unfold moved charges;ring
  have hi := (((hasDerivAt_id' (0:ℝ)).const_add c).mul
    (charges_deriv hf (lawLow_bd r c) a z 1))
  have hv := ((residual_deriv hf r τ c).const_mul (a^4)).add hi
  have hx : charges f a z 1 (weight (lawLow r c) 0) =
      a^2*z*volume.real (selected f)+a*z^2*q f := by
    simp only [charges,weight,zero_mul,add_zero,one_mul,mul_one,Action.one,
      integral_indicator_one (selected_meas hf),integral_indicator_one measurableSet_Iio,massIio,q]
  rw [heq]
  simp only [add_zero,hx,one_mul] at hv
  rw [← stationary_low hf hs hc he]
  convert hv using 1
  ring

#print axioms moved_deriv
end Colouring.Continuum.WeightedLayer
