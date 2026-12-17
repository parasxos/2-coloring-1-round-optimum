module

public import TreeWeightedTransfer
public import TreeWeightedScale

@[expose] public section


/-! W06. Identify the two hinges directly from the initial class.
The initial class can be taken modulo null sets. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Weighted

variable {f : Rule} {c L M : I} {P : ℝ}

open Colouring.Tree

def Pinned (f : Rule) (r : I) :=
  ∀ᵐ v : T, v.1 < r → f v = true → (inDeg f v.2:ℝ) = 1

lemma selected_meas (hf : Measurable f) : MeasurableSet (selected f) :=
  measurableSet_eq_fun (inDeg_meas hf).subtype_val measurable_const

lemma hinge (hf : Measurable f) (hr : Pinned f c) :
    hingeIn (1-(c:ℝ)) (event f) = (c:ℝ)*volume.real (selected f) := by
  rw [← integral_indicator_one (selected_meas hf),← integral_const_mul,hingeIn]
  apply integral_congr_ae
  unfold Pinned at hr
  rw [Measure.volume_eq_prod] at hr
  filter_upwards [Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hr)]
    with p hp
  change max ((inDeg f p:ℝ)-(1-c)) 0 = _
  by_cases h : p ∈ selected f
  · rw [indicator_of_mem h,Pi.one_apply,show (inDeg f p:ℝ)=1 from h,sub_sub_cancel,
      max_eq_left c.2.1,mul_one]
  have hi : (inDeg f p:ℝ) ≤ 1-c := by
    rw [← length]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [hp,volume.ae_ne c] with x hx hn h'
    exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h₀ => h (hx h₀ h')) hn.symm
  rw [indicator_of_notMem h,mul_zero,max_eq_right (sub_nonpos.mpr hi)]

def excess (f : Rule) (c : I) :=
  upperProduct c f-upperLoss c f-upperLoss c (flipOuter f)

theorem top_charge (hf : Measurable f) (ha : Alternating f)
    (hr : OneAtTies (1-(c:ℝ)) f) (hl : Pinned f c) (hl' : Pinned (flipOuter f) c) :
    actionScore (1-(c:ℝ)) f (Tree.top f) =
      2*(1-(c:ℝ))-2*Tree.M (event f) +
      (c:ℝ)*(volume.real (selected f)+volume.real (selected (flipOuter f)))+excess f c := by
  have he := hr.top_formula hf ha (s:=c) (by ring)
  rw [WeakTopFormula,hinge hf hl,
    ← show hingeIn (1-(c:ℝ)) (event (flipOuter f)) = hingeOut (1-(c:ℝ)) (event f)
      from reverse_hinge (event f) _, hinge (flipOuter_meas hf) hl'] at he
  rw [he,excess]
  ring

lemma excess_flip (ha : Alternating f) (c : I) : excess (flipOuter f) c = excess f c := by
  have e := reflected_tail ha (s:=c) (q:=1) c.2.2
  have hh : reflectAbove c 1 = c := by
    apply Subtype.ext
    rw [reflectAbove_val c.2.2,show ((1:I):ℝ)=1 from rfl];ring
  have he : Ioc c 1 = Ioi c := by ext x;exact ⟨fun h => h.1,fun h => ⟨h,x.2.2⟩⟩
  rw [hh,← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,he] at e
  have h : upperProduct c f = upperProduct c (flipOuter f) := e
  change upperProduct c (flipOuter f)-upperLoss c (flipOuter f)-upperLoss c f = _
  rw [excess,h]
  ring

#print axioms top_charge
#print axioms excess_flip
end Colouring.Continuum.WeightedLayer
