module

public import SharpEdgeTrial

@[expose] public section


/-! A rectangular layer formula shared by the edge and plateau estimates. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

def shortArea (f : Rule) (v : I) := ∫ z, min (v:ℝ) (inverseTrace f z)

lemma inverse_integrable (f : Rule) : Integrable (inverseTrace f) volume :=
  PairStep.price_int (inverseTrace_mono _).measurable (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

lemma lower_inter_length {S : Set I} (h : IsLowerSet S) (v : I) :
    volume.real (S ∩ Iio v) = min (v:ℝ) (volume.real S) := by
  have he : volume.real (Iio v) = (v:ℝ) := by
    rw [measureReal_def,unitInterval.volume_Iio,ENNReal.toReal_ofReal v.2.1]
  by_cases hu : v ∈ S
  · have hs : Iio v ⊆ S := fun _ hz => h (le_of_lt hz) hu
    rw [inter_eq_self_of_subset_right hs,he,min_eq_left (he.symm.trans_le (measureReal_mono hs))]
  have hs : S ⊆ Iio v := fun _ hz => lt_of_not_ge (fun hh => hu (h hh hz))
  rw [inter_eq_self_of_subset_left hs,min_eq_right ((measureReal_mono hs).trans_eq he)]

theorem short_layer (ha : Alternating f) (b v : I) :
    (∫ x in Ioi b, min (v:ℝ) (inverseTrace f x)) =
      ∫ z in Iio v, 1-max (b:ℝ) (upperTrace f z:ℝ) := by
  let S := {p : I × I | upperTrace f p.1 ≤ p.2}
  have ms : MeasurableSet S := measurableSet_le
    ((upperTrace_mono ha).measurable.comp measurable_fst) measurable_snd
  let g := S.indicator (1:I × I → ℝ)
  have ig : Integrable g ((volume.restrict (Iio v)).prod (volume.restrict (Ioi b))) :=
    (integrable_const 1).indicator ms
  have e (x : I) : min (v:ℝ) (inverseTrace f x) = ∫ z in Iio v, g (z,x) := by
    let A := {z | upperTrace f z ≤ x}
    have hm : MeasurableSet A := measurableSet_le (upperTrace_mono ha).measurable measurable_const
    have hl : IsLowerSet A := fun _ _ he hh => (upperTrace_mono ha he).trans hh
    change min (v:ℝ) (volume.real A) = ∫ z in Iio v, A.indicator (1:I → ℝ) z
    rw [integral_indicator_one hm,← lower_inter_length hl,measureReal_def,measureReal_def,
      Measure.restrict_apply hm]
  simp_rw [e]
  rw [← integral_integral_swap (f:=fun z x => g (z,x)) ig]
  apply setIntegral_congr_fun measurableSet_Iio
  intro z _
  change (∫ x in Ioi b, (Ici (upperTrace f z)).indicator (1:I → ℝ) x) = _
  rw [integral_indicator_one measurableSet_Ici,measureReal_def,Measure.restrict_apply measurableSet_Ici]
  have h₀ : Ici (upperTrace f z) ∩ Ioi b =ᵐ[volume] Ioi (max b (upperTrace f z)) := by
    filter_upwards [volume.ae_ne (upperTrace f z)] with x hx
    simp only [mem_inter_iff,mem_Ici,mem_Ioi,max_lt_iff]
    exact ⟨fun h => ⟨h.2,lt_of_le_of_ne h.1 hx.symm⟩,fun h => ⟨h.2.le,h.1⟩⟩
  rw [measure_congr h₀,unitInterval.volume_Ioi,ENNReal.toReal_ofReal
    (sub_nonneg.mpr (max b (upperTrace f z)).2.2)]
  rfl

theorem shortArea_eq (ha : Alternating f) (v : I) :
    shortArea f v = ∫ z in Iio v, 1-(upperTrace f z:ℝ) := by
  have h₀ : Ioi (0:I) =ᵐ[volume] univ := by
    filter_upwards [volume.ae_ne (0:I)] with x hx
    exact iff_of_true (show x ∈ Ioi (0:I) from lt_of_le_of_ne (α := I) x.2.1 hx.symm) (mem_univ _)
  have he := short_layer ha 0 v
  rw [setIntegral_congr_set h₀,setIntegral_univ] at he
  refine he.trans (setIntegral_congr_fun measurableSet_Iio fun z _ => ?_)
  rw [show ((0:I):ℝ) = 0 from rfl,max_eq_right (upperTrace f z).2.1]

theorem shortArea_cut (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    shortArea f (lowerCut f) = q f*(1-q f) - area f := by
  rw [shortArea_eq ha]
  have he : (∫ z in Iio (lowerCut f), 1-(upperTrace f z:ℝ)) =
      ∫ z in Iio (lowerCut f), (1-q f) - width f z := by
    apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [width_trace hf ha h] with z hz
    intro he
    rw [hz he]
    ring
  rw [he,integral_sub (integrable_const _) (width_int hf ha).integrableOn,
    setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Iio,
    ENNReal.toReal_ofReal (lowerCut f).2.1]
  rfl

#print axioms short_layer
#print axioms shortArea_cut
end Colouring.Continuum
