module

public import TreeTopAxis
public import TreeCharge
public import TreeArea
public import StrictBottomWeight

@[expose] public section


/-!
Z06. Nullity of the top plateau annihilates the center action. The
remaining two corrections are nonpositive, forcing both of them to
vanish. This identifies the bottom weights with the full tail widths.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree
open Colouring.Continuum.Action

variable {f : Rule}

lemma inverse_layer (ha : Alternating f) :
    (∫ i, inverseTrace f i) = ∫ i, tailWidth f i := by
  let S := {p : I × I | upperTrace f p.1 ≤ p.2}
  have ms : MeasurableSet S := measurableSet_le
    ((upperTrace_mono ha).measurable.comp measurable_fst) measurable_snd
  let g := S.indicator (1:I × I → ℝ)
  have ig : Integrable g volume := (integrable_const 1).indicator ms
  rw [Measure.volume_eq_prod] at ig
  have e : (∫ i, inverseTrace f i) = ∫ i, ∫ z : I, g (z,i) := by
    apply integral_congr_ae
    filter_upwards with i
    change _ = ∫ z, {z | upperTrace f z ≤ i}.indicator (1:I → ℝ) z
    rw [integral_indicator_one (measurableSet_le (upperTrace_mono ha).measurable measurable_const)]
    rfl
  rw [e,← integral_integral_swap (f:=fun z i => g (z,i)) ig]
  apply integral_congr_ae
  filter_upwards with z
  change (∫ i, (Ici (upperTrace f z)).indicator (1:I → ℝ) i) = _
  rw [integral_indicator_one measurableSet_Ici,measureReal_def,unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f z).2.2)]
  rfl

private lemma empty_inner (h : volume {p | threshold f p = 1} = 0) :
    inner 1 (hiL f) (hiC f) (hiR f) = 0 := by
  have he : ∀ᵐ p, p ∉ hiC f := by rw [ae_iff]; simpa [hiC] using h
  have eq : ∀ᵐ p, one (hiC f) p = 0 := he.mono fun _ e => indicator_of_notMem e _
  unfold Action.inner
  rw [integral_eq_zero_of_ae eq,
    integral_eq_zero_of_ae (eq.mono fun p e => by simp [e]),
    integral_eq_zero_of_ae (eq.mono fun p e => by simp [e])]
  ring

private lemma correction_zero_price (f : Rule) :
    correction 1 f = -(∫ i, inverseCost 0 f i) := by
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with i
  simp only [inverseCost,show ((0:I):ℝ) = 0 from rfl,sub_zero,max_eq_left
    (show 0 ≤ inverseTrace f i from measureReal_nonneg)]
  ring

private lemma inverseWeight (hf : Measurable f) (ha : Alternating f) (hm : Minimal 0 f)
    (h : (∫ i, inverseCost 0 f i) = 0) : wL f =ᵐ[volume] tailWidth f := by
  have h₀ : 0 ≤ inverseCost 0 f :=
    fun x => mul_nonneg (tailWidth_box _ _).1 (le_max_right _ _)
  have hz := (integral_eq_zero_iff_of_nonneg h₀ (inverseCost_int ha 0)).mp h
  filter_upwards [hz,weight_bounds hf ha hm,volume.ae_ne (lowerCut f)] with i hi hw hc
  rcases hc.lt_or_gt with he|he
  · exact hw.2 he
  rw [wL_above ha he]
  obtain ⟨z,hz⟩ := iInf_lt_iff.mp he
  obtain ⟨hz',he'⟩ := iInf_lt_iff.mp hz
  have hh : 0 < inverseTrace f i :=
    lt_of_lt_of_le (show (0:ℝ) < z from hz') (le_inverseTrace ha he'.le)
  change tailWidth f i * max (inverseTrace f i - ((0:I):ℝ)) 0 = 0 at hi
  rw [show ((0:I):ℝ) = 0 from rfl,sub_zero,max_eq_left hh.le] at hi
  exact ((mul_eq_zero.mp hi).resolve_right hh.ne').symm

theorem Selected.null_top (a : Selected f) (h : volume {p | threshold f p = 1} = 0) :
    H f = 0 ∧ wL f =ᵐ[volume] tailWidth f ∧
      wL (flipOuter f) =ᵐ[volume] tailWidth (flipOuter f) := by
  have e := (a.best.endpoints a.meas a.alt).2
  rw [action_formula a.meas 1 (Tree.top f) (hiL_meas a.meas) (hiC_meas a.meas) (hiR_meas a.meas)
    (lastL a.alt) (lastC a.alt) (lastR a.alt),outer_L a.meas a.alt a.response,
    outer_R a.meas a.alt a.response,empty_inner h,correction_zero_price,correction_zero_price] at e
  have pos (g : Rule) : 0 ≤ ∫ i, inverseCost 0 g i :=
    integral_nonneg fun _ => mul_nonneg (tailWidth_box _ _).1 (le_max_right _ _)
  have e' : H f + (∫ i, inverseCost 0 f i) + (∫ i, inverseCost 0 (flipOuter f) i) = 0 := by
    unfold H
    rw [agreement_event a.meas]
    change mean f - 2*(1 - 2*mean f + 2*J (event f)) + _ + _ = 0
    rw [show M (event f) = mean f from rfl] at e
    linarith only [e]
  have nn : 0 ≤ H f := a.min.top_nonneg a.meas
  refine ⟨?_,inverseWeight a.meas a.alt a.min ?_,
    inverseWeight (flipOuter_meas a.meas) (flipOuter_alt a.alt)
      (flipOuter_minimal a.meas a.min) ?_⟩ <;>
    linarith only [e',nn,pos f,pos (flipOuter f)]

theorem Selected.null_balance (a : Selected f) (h : volume {p | threshold f p = 1} = 0) :
    (lowerCut f:ℝ)*(1-(lowerCut f:ℝ)) - area f =
      (lowerCut (flipOuter f):ℝ)*(1-(lowerCut (flipOuter f):ℝ)) - area (flipOuter f) := by
  obtain ⟨_,hl,hr⟩ := a.null_top h
  rw [← area_layer a.meas a.alt,← area_layer (flipOuter_meas a.meas) (flipOuter_alt a.alt),
    integral_congr_ae hl,integral_congr_ae hr,← inverse_layer a.alt,
    ← inverse_layer (flipOuter_alt a.alt)]
  exact a.top_axis h

end Colouring.Continuum

#print axioms Colouring.Continuum.Selected.null_top
#print axioms Colouring.Continuum.Selected.null_balance
