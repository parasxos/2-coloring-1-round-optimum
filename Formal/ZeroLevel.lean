module

public import ZeroTrial
public import ZeroOverflow

@[expose] public section


open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.BasePair

def test (f : Rule) := {i : I | wL f i < (lowerCut (flipOuter f):ℝ)}

variable {f : Rule}

lemma test_meas (hf : Measurable f) (ha : Alternating f) : MeasurableSet (test f) :=
  measurableSet_lt (wL_meas hf ha) measurable_const

lemma charge_eq (hf : Measurable f) (ha : Alternating f) :
    charge (lowerCut (flipOuter f)) (wL f) =
      (lowerCut (flipOuter f):ℝ)*volume.real (test f) - ∫ i in test f, wL f i := by
  let t := (lowerCut (flipOuter f):ℝ)
  have he (z : I) : max (t-wL f z) 0 = (test f).indicator (fun i => t-wL f i) z := by
    by_cases hz : wL f z < t
    · rw [indicator_of_mem (show z ∈ test f from hz), max_eq_left (sub_nonneg.mpr hz.le)]
    · rw [indicator_of_notMem (show z ∉ test f from hz), max_eq_right (sub_nonpos.mpr (le_of_not_gt hz))]
  change (∫ z,max (t-wL f z) 0) = t*volume.real (test f) - _
  simp_rw [he]
  rw [integral_indicator (test_meas hf ha),integral_sub (integrable_const _) (wL_int hf ha).integrableOn,
    setIntegral_const,smul_eq_mul,mul_comm]

lemma charge_value (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    charge (lowerCut (flipOuter f)) (wL f) =
      (lowerCut (flipOuter f):ℝ)*(1-(lowerCut f:ℝ)) + overflow f := by
  let t := (lowerCut (flipOuter f):ℝ)
  let q := lowerCut f
  let g (i : I) := max (t-wL f i) 0
  have hi : Integrable g volume :=
    ((integrable_const t).sub (wL_int hf ha)).sup (integrable_const 0)
  have he : (∫ i in Iio q, g i) = overflow f := by
    apply setIntegral_congr_ae measurableSet_Iio
    filter_upwards [weight_bounds hf ha h] with i hi
    intro hq
    unfold g
    rw [hi.2 hq]
    congr 1
    unfold t
    ring
  have hc : (∫ i in (Iio q)ᶜ, g i) = t*(1-(q:ℝ)) := by
    have e : (∫ i in (Iio q)ᶜ, g i) = ∫ _ in (Iio q)ᶜ, t := by
      apply setIntegral_congr_ae measurableSet_Iio.compl
      filter_upwards [volume.ae_ne q] with i hi
      intro hx
      have hh : q < i := lt_of_le_of_ne (le_of_not_gt hx) (Ne.symm hi)
      unfold g
      rw [wL_above ha hh,sub_zero,max_eq_left (show 0 ≤ t from (lowerCut _).2.1)]
    rw [e,setIntegral_const,smul_eq_mul,measureReal_compl measurableSet_Iio,
      probReal_univ,measureReal_def,unitInterval.volume_Iio,ENNReal.toReal_ofReal q.2.1,mul_comm]
  change (∫ z, g z) = _
  rw [← integral_add_compl measurableSet_Iio hi,he,hc,add_comm]

lemma test_size (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (ht : 0 < (lowerCut (flipOuter f):ℝ)) :
    volume.real (test f) = 1-(lowerCut f:ℝ) + tailMass f := by
  let q := lowerCut f
  let t := (lowerCut (flipOuter f):ℝ)
  let W := {i | i < q ∧ 1-t < (upperTrace f i:ℝ)}
  have hm : MeasurableSet W := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono ha).measurable.subtype_val)
  have he : test f =ᵐ[volume] (Ioi q ∪ W) := by
    filter_upwards [weight_bounds hf ha h,volume.ae_ne q] with i hi hn
    change wL f i < t ↔ q < i ∨ (i < q ∧ 1-t < (upperTrace f i:ℝ))
    rcases lt_or_gt_of_ne hn with hl|hu
    · rw [hi.2 hl,or_iff_right hl.not_gt,and_iff_right hl]
      constructor <;> intro e <;> linarith
    · rw [wL_above ha hu]
      exact iff_of_true ht (Or.inl hu)
  have hd : Disjoint (Ioi q) W := disjoint_left.mpr fun _ hi hw => hw.1.not_gt hi
  rw [measureReal_congr he,measureReal_union hd hm,measureReal_def volume (Ioi q),
    unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr q.2.2)]
  rfl

end Colouring.Continuum.BasePair
