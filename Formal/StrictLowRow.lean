module

public import StrictLowOutgoing

@[expose] public section


/-! Row costs in the low region and the product bound. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau
open Collapse (Bounded)

variable {f : Rule}

def rowCost (f : Rule) (x : I) := ∫ z in Iio (lowerCut f),
  max ((upperTrace (flipOuter f) x:ℝ) + upperTrace f z - 1) 0

def rowKernel (f : Rule) (x : I) := 1 - q f * (upperTrace (flipOuter f) x:ℝ) + rowCost f x

lemma rowCost_pos (f : Rule) (x : I) : 0 ≤ rowCost f x :=
  integral_nonneg fun _ => le_max_right _ _

lemma cost_bounded (ha : Alternating f) : Bounded (fun p : P =>
    max ((upperTrace (flipOuter f) p.1:ℝ) + upperTrace f p.2 - 1) 0) := by
  refine Bounded.unit ((((upperTrace_mono (flipOuter_alt ha)).measurable.subtype_val.comp
    measurable_fst).add ((upperTrace_mono ha).measurable.subtype_val.comp measurable_snd)
    |>.sub measurable_const).max measurable_const) ?_
  intro p
  exact ⟨le_max_right _ _,max_le (by linarith only [(upperTrace (flipOuter f) p.1).2.2,
    (upperTrace f p.2).2.2]) zero_le_one⟩

lemma rowCost_bd (ha : Alternating f) : Bounded (rowCost f) := by
  have he := ((cost_bounded ha).indicator (measurableSet_Iio.preimage
    (measurable_snd (α:=I) (β:=I)) (t:=Iio (lowerCut f)))).row
  have eq : rowCost f = fun x => ∫ z, (Iio (lowerCut f)).indicator
      (fun z => max ((upperTrace (flipOuter f) x:ℝ) + upperTrace f z - 1) 0) z := by
    funext x
    exact (integral_indicator measurableSet_Iio).symm
  rw [eq]
  exact he

lemma rowKernel_bd (ha : Alternating f) : Bounded (rowKernel f) :=
  ((Bounded.const 1).sub ((Bounded.const _).mul
    (Bounded.unit (upperTrace_mono (flipOuter_alt ha)).measurable.subtype_val
      (fun x => (upperTrace (flipOuter f) x).2)))).add (rowCost_bd ha)

lemma rowCost_le (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) (hu : 0 < u f)
    (hc : ∀ᵐ z, z < lowerCut f → (upperTrace f z:ℝ) ≤ 1 - t f)
    {x : I} (hx : 0 < x) (hb : (upperTrace (flipOuter f) x:ℝ) ≤ 1-q f) :
    rowCost f x ≤ area f/u f * V f x := by
  have hi := ((cost_bounded ha).comp (measurable_const (a:=x) |>.prodMk measurable_id)).int
  rw [div_mul_eq_mul_div,le_div_iff₀ hu,rowCost,area,← integral_mul_const,← integral_mul_const]
  refine setIntegral_mono_on_ae (hi.mul_const _).integrableOn
    ((width_int hf ha).mul_const _).integrableOn measurableSet_Iio ?_
  filter_upwards [width_trace hf ha h,hc,width_range hf ha h] with z hz he hw
  intro hl
  have hv : 0 ≤ V f x := sub_nonneg.mpr (lowerCut_le_upperTrace _ hx)
  rcases le_total ((upperTrace (flipOuter f) x:ℝ) + upperTrace f z - 1) 0 with l|l
  · rw [max_eq_right l,zero_mul]
    exact mul_nonneg (hw hl).1 hv
  rw [max_eq_left l,hz hl,V,u]
  linarith only [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (he hl))]

#print axioms rowCost_le
end Colouring.Continuum.Hessian
