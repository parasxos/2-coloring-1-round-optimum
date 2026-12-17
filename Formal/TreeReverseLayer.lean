module

public import StrictBudget
public import StrictPlateau

@[expose] public section


/-! P01. Restricting the inverse area to the central interval clips
the original width at the central length. The initial interval can
also be shortened for the refined reverse tail estimate. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open ZPlateau

variable {f : Rule}

lemma core_exc (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {x : I} (hx : x ∈ core f) : q f = A f x + exc f x := by
  refine le_antisymm (lower_exc f x) ?_
  let L := {y | upperTrace f y ≤ x}
  let R := {y | y < lowerCut f ∧ x < upperTrace f y}
  have e : L ∪ R ⊆ Iic (lowerCut f) := by
    rintro y (hy|hy)
    · change y ≤ lowerCut f
      by_contra! h'
      have hi : edge f ≤ upperTrace f y := exterior_trace hf ha h h'
      exact hx.2.not_ge (hi.trans hy)
    exact hy.1.le
  have hd : Disjoint L R := disjoint_left.mpr fun _ l r => r.2.not_ge l
  have mr : MeasurableSet R := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono ha).measurable.subtype_val)
  have he := measureReal_mono (μ:=volume) e
  rw [measureReal_union hd mr,measureReal_def volume (Iic _),unitInterval.volume_Iic,
    ENNReal.toReal_ofReal (lowerCut f).2.1] at he
  exact he

theorem cut_exc_eq (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {w : I} (hw : w ≤ lowerCut f) :
    (∫ x in core f, volume.real {y | y < w ∧ x < upperTrace f y}) =
      ∫ y in Iio w, clipped f y := by
  let S := {p : I × I | p.1 < upperTrace f p.2}
  have ms : MeasurableSet S := measurableSet_lt measurable_fst
    ((upperTrace_mono ha).measurable.comp measurable_snd)
  let g := S.indicator (1:I × I → ℝ)
  let R := core f
  let L := Iio w
  have ig : Integrable g ((volume.restrict R).prod (volume.restrict L)) :=
    (integrable_const 1).indicator ms
  have e (x : I) : volume.real {y | y < w ∧ x < upperTrace f y} = ∫ y in L, g (x,y) := by
    let V := {y | x < upperTrace f y}
    have mv : MeasurableSet V := measurableSet_lt measurable_const (upperTrace_mono ha).measurable
    change volume.real (L ∩ V) = ∫ y in L, V.indicator (1:I → ℝ) y
    rw [integral_indicator_one mv,measureReal_def,measureReal_def,Measure.restrict_apply mv,inter_comm]
  simp_rw [e]
  rw [integral_integral_swap (f:=fun x y => g (x,y)) ig]
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [width_trace hf ha h,width_range hf ha h] with y he hr
  intro hy
  have iy : y < lowerCut f := lt_of_lt_of_le hy hw
  change (∫ x in R, (Iio (upperTrace f y)).indicator (1:I → ℝ) x) = min (width f y) (u f)
  have eq : Iio (upperTrace f y) ∩ R = Ioo (lowerCut f) (min (upperTrace f y) (edge f)) := by
    ext x
    simp only [mem_inter_iff,mem_Iio,R,core,mem_Ioo,lt_min_iff]
    tauto
  rw [integral_indicator_one measurableSet_Iio,measureReal_def,Measure.restrict_apply measurableSet_Iio,
    eq,unitInterval.volume_Ioo,← unitInterval.volume_Icc,← measureReal_def,unit_len]
  have hu : 0 ≤ u f := le_trans (by norm_num : (0:ℝ) ≤ 0.07072) (h.cut_bounds hf ha).2.2.le
  rw [max_eq_left,he iy,u_edge]
  · change min (upperTrace f y:ℝ) (edge f:ℝ) - q f = _
    rw [min_sub_sub_right]
  · change 0 ≤ min (upperTrace f y:ℝ) (edge f:ℝ) - q f
    have hh := (hr iy).1
    rw [he iy] at hh
    rw [u_edge] at hu
    exact sub_nonneg.mpr (le_min (sub_nonneg.mp hh) (sub_nonneg.mp hu))

lemma X_clip_min (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    X f = q f*u f-(area f-overflow f) := by
  have hp : 0 ≤ u f := le_trans (by norm_num : (0:ℝ) ≤ 0.07072) (h.cut_bounds hf ha).2.2.le
  have hl : lowerCut f ≤ edge f := (show q f ≤ (edge f:ℝ) from
    sub_nonneg.mp (((u_edge f).symm.trans_ge hp)))
  have he : volume.real (core f) = u f := (massIoo hl).trans (u_edge f).symm
  have hm : (∫ x in core f, A f x + exc f x) = ∫ _ in core f, q f := by
    exact setIntegral_congr_fun measurableSet_Ioo (fun x hx => (core_exc hf ha h hx).symm)
  rw [integral_add (int_unit (mA f) (A_box f)).integrableOn (exc_int f).integrableOn,
      setIntegral_const,smul_eq_mul,he,mul_comm,← X] at hm
  have h₀ : (∫ x in core f, exc f x) = area f-overflow f :=
    (cut_exc_eq hf ha h le_rfl).trans (clip_eq hf ha h)
  exact eq_sub_of_add_eq (h₀ ▸ hm)

theorem X_clip (h : Selected f) : X f = q f*u f-(area f-overflow f) :=
  X_clip_min h.meas h.alt h.min

theorem Y_eq (f : Rule) : Y f = X (flipOuter f) := by
  have he : (core f).indicator (ZPlateau.B f) = fun x =>
      (core (flipOuter f)).indicator (A (flipOuter f)) (σ x) := by
    funext x
    have equiv : x ∈ core f ↔ σ x ∈ core (flipOuter f) := by
      refine ⟨core_flip,fun l => ?_⟩
      have hh := core_flip l
      rw [unitInterval.symm_symm] at hh
      exact hh
    by_cases h : x ∈ core f
    · rw [indicator_of_mem h,indicator_of_mem (equiv.mp h)]
      rfl
    rw [indicator_of_notMem h,indicator_of_notMem (mt equiv.mpr h)]
  have hm := (mA (flipOuter f)).indicator (show MeasurableSet (core (flipOuter f)) from measurableSet_Ioo)
  unfold Y X
  rw [← integral_indicator (show MeasurableSet (core f) from measurableSet_Ioo),he,← integral_map unitInterval.measurePreserving_symm.aemeasurable
    hm.aestronglyMeasurable,unitInterval.measurePreserving_symm.map_eq,integral_indicator (show MeasurableSet (core (flipOuter f)) from measurableSet_Ioo)]

theorem Y_clip (h : Selected f) : Y f = t f*u f-T₀ f := by
  rw [Y_eq,X_clip_min (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min),u_flip,← h.overflow_control.1]
  rfl

#print axioms cut_exc_eq
#print axioms X_clip
#print axioms Y_clip

end Colouring.Continuum.Intermediate
