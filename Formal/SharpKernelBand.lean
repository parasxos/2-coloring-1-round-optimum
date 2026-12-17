module

public import SharpKernelBudget

@[expose] public section


/-! P16. Only intermediate columns can have a positive row cost.
The estimates apply to the original optimizer, including arbitrarily
short intervals immediately below the smaller cut. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Hessian

def chargedColumns (f : Rule) : Set I :=
  Ioo (lowerCut (flipOuter f)) (lowerCut f) ∩
    {x | 1-t f-0.05 < (upperTrace f x:ℝ)}

def columnLength (f : Rule) := volume.real (chargedColumns f)

namespace Endpoint
variable {f g : Rule} {e X s m : I} (a : Endpoint f g e X s m)
include a

lemma charged_meas : MeasurableSet (chargedColumns f) :=
  measurableSet_Ioo.inter (measurableSet_lt measurable_const
    (upperTrace_mono a.active.sel.alt).measurable.subtype_val)

lemma charged_gap : columnLength f ≤ q f-t f :=
  (measureReal_mono (μ:=volume) (show chargedColumns f ⊆
    Ioo (lowerCut (flipOuter f)) (lowerCut f) from inter_subset_left)).trans_eq
      (massIoo a.active.sel.orient)

lemma charged_length : columnLength f ≤ 1.246*(area f/u f) := by
  let c := u f-0.05
  have he : (∫ x in Iio (lowerCut f), (chargedColumns f).indicator (fun _ => c) x) ≤ area f := by
    refine setIntegral_mono_on_ae ((integrable_const _).indicator a.charged_meas).integrableOn
      (width_int a.common.meas a.common.alt).integrableOn measurableSet_Iio ?_
    filter_upwards [width_trace a.common.meas a.common.alt a.common.opt,
      width_range a.common.meas a.common.alt a.common.opt] with x hx hw hl
    by_cases h : x ∈ chargedColumns f
    · rw [indicator_of_mem h,hx hl]
      have hp : 1-t f-0.05 < (upperTrace f x:ℝ) := h.2
      unfold c u
      linarith only [hp]
    rw [indicator_of_notMem h]
    exact (hw hl).1
  have hl : chargedColumns f ⊆ Iio (lowerCut f) := fun _ h => h.1.2
  rw [setIntegral_indicator a.charged_meas,inter_eq_self_of_subset_right hl,setIntegral_const,
    smul_eq_mul] at he
  rw [← mul_div_assoc,le_div_iff₀ (upos a.active.sel)]
  have hh : u f ≤ 1.246*c := by unfold c; linarith only [a.active.sel.cuts.2.2.1]
  unfold columnLength
  linarith only [he,mul_le_mul_of_nonneg_left hh
    (measureReal_nonneg (μ:=volume) (s:=chargedColumns f))]

lemma charged_row : ∀ᵐ x, x<lowerCut (flipOuter g) → rowCost g x ≤ columnLength f * V g x := by
  filter_upwards [a.dual,volume.ae_ne (0:I)] with x hx hn hl
  have hv : V f x < 0.05 := by
    rw [a.right] at hl
    linarith only [a.narrow hl hl,V_pos (flipOuter f) (lt_of_le_of_ne x.2.1 hn.symm)]
  have he : rowCost g x ≤ ∫ z in Iio (lowerCut g),
      (chargedColumns f).indicator (fun _ => V g x) z := by
    have hi := ((cost_bounded a.flat.alt).comp (measurable_const (a:=x) |>.prodMk measurable_id)).int
    refine setIntegral_mono_on_ae hi.integrableOn
      ((integrable_const _).indicator a.charged_meas).integrableOn measurableSet_Iio ?_
    filter_upwards [a.trace,volume.ae_ne (lowerCut (flipOuter f))] with z hz hz' hy
    rw [a.left] at hy
    rw [hx,hz]
    by_cases hh : z ∈ chargedColumns f
    · rw [indicator_of_mem hh,V,hx,a.t_eq]
      refine max_le ?_ (V_pos _ (lt_of_le_of_ne x.2.1 hn.symm))
      linarith only [a.active.proj.caps.1 z hy]
    rw [indicator_of_notMem hh]
    apply max_le _ le_rfl
    rcases lt_or_gt_of_ne hz' with h|h
    · rw [a.right] at hl
      linarith only [a.square_bound h hl]
    have h₀ : (upperTrace f z:ℝ) ≤ 1-t f-0.05 :=
      le_of_not_gt fun h' => hh ⟨⟨h,hy⟩,h'⟩
    unfold V at hv
    linarith only [hv,h₀]
  have hs : chargedColumns f ⊆ Iio (lowerCut f) := fun _ h => h.1.2
  rw [a.left,setIntegral_indicator a.charged_meas,inter_eq_self_of_subset_right hs,
    setIntegral_const,smul_eq_mul] at he
  exact he

theorem band_discriminant {x y : I}
    (hx : x<lowerCut (flipOuter f)) (hy : y<lowerCut (flipOuter f)) :
    ∃ r v : ℝ, 0 ≤ r ∧ 0 ≤ v ∧ V (flipOuter f) x ≤ r ∧ V f y ≤ v ∧
      max ((q f-bCut f-columnLength f)*v+(t f+bCut f)*r) 0 ^ 2 ≤
        4*hessianCost f*(r*v+columnLength f*v) := by
  obtain ⟨r,v,hr,hv,hr',hv',he⟩ := a.interval (mixed_general a) a.charged_row a.row_zero hx hy
  rw [a.pin,sub_self,mul_zero,sub_zero,sub_zero,zero_mul,add_zero] at he
  exact ⟨r,v,hr,hv,hr',hv',he⟩

theorem band_bound {x y : I} (hx : x<lowerCut (flipOuter f)) (hy : y<lowerCut (flipOuter f)) :
    V (flipOuter f) x + V f y < min 0.008 ((q f-t f)/2) := by
  obtain ⟨r,v,hr,hv,hr',hv',he⟩ := a.band_discriminant hx hy
  have hh := a.budget measureReal_nonneg a.charged_gap a.charged_length
  exact lt_of_le_of_lt (add_le_add hr' hv') (lt_min_iff.mpr (hh.drop hr hv he))

#print axioms band_bound
end Endpoint
end Colouring.Continuum
