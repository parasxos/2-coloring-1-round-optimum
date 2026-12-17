module

public import TreeTradeTrace
public import SharpProjectionFinal

@[expose] public section


/-! Endpoint contraction via the lower inverse and the clipped upper traces. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau
variable {f : Rule}

lemma lower_trace_mass (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    (∫ x, (lowerTrace f x:ℝ)) = ∫ y in Iio (lowerCut f), 1 - (upperTrace f y:ℝ) := by
  let S := {p : I × I | p.2 < lowerTrace f p.1}
  let l := S.indicator (1:I × I → ℝ)
  have ml := (lowerTrace_mono ha).measurable
  have ms : MeasurableSet S := measurableSet_lt measurable_snd (ml.comp measurable_fst)
  have hi : Integrable l (volume.prod (volume.restrict (Iio (lowerCut f)))) :=
    (integrable_const 1).indicator ms
  calc
    _ = ∫ x, ∫ y in Iio (lowerCut f), l (x,y) := by
      apply integral_congr_ae
      filter_upwards [volume.ae_ne (1:I)] with x hx
      have hh := lower_le_cut (f:=f) (lt_of_le_of_ne (show x ≤ (1:I) from x.2.2) hx)
      change _ = ∫ y in Iio (lowerCut f), (Iio (lowerTrace f x)).indicator (1:I → ℝ) y
      rw [integral_indicator_one measurableSet_Iio,measureReal_def,Measure.restrict_apply
        measurableSet_Iio,inter_eq_self_of_subset_left (Iio_subset_Iio hh),unitInterval.volume_Iio,
        ENNReal.toReal_ofReal (lowerTrace f x).2.1]
    _ = _ := by
      rw [integral_integral_swap (f:=fun x y => l (x,y)) hi]
      apply setIntegral_congr_ae measurableSet_Iio
      filter_upwards [bottom_inverse hf ha h] with y hy
      intro he
      rw [(hy (trace_below_cut hf ha h he)).2]
      have hm : MeasurableSet {x | lowerTrace f x ≤ y} := measurableSet_le ml measurable_const
      have ht : (fun x => l (x,y)) = ({x | lowerTrace f x ≤ y}ᶜ : Set I).indicator (1:I → ℝ) := by
        funext x
        simp [l,S,indicator]
      rw [ht,integral_indicator_one hm.compl,measureReal_compl hm,probReal_univ]

def traceCharge (f : Rule) (x : I) := max ((upperTrace f x:ℝ)-upperCut f) 0

lemma traceCharge_int (ha : Alternating f) : Integrable (traceCharge f) volume :=
  (((int_unit (upperTrace_mono ha).measurable.subtype_val
    (fun i => (upperTrace f i).2)).sub (integrable_const _))).sup (integrable_const _)

lemma trace_contract (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hn : volume {p | threshold f p = 1} ≠ 0) :
    (∫ x, (lowerTrace f x:ℝ)) + (∫ x, (upperTrace f x:ℝ)) - upperExtra f =
      1 - aCut f*(upperCut f-q f) - (∫ x in Iio (lowerCut f), traceCharge f x) := by
  let q₀ := lowerCut f
  let L := upperRank f
  have hq : q₀ ≤ L := upper_cut_ge hf ha h
  have hi := int_unit (upperTrace_mono ha).measurable.subtype_val (fun i => (upperTrace f i).2)
  change _ + _ - (∫ x in Iio L, traceCharge f x) = _
  rw [lower_trace_mass hf ha h,initial_split (traceCharge_int ha) hq]
  have hm : (∫ x in Iio q₀, 1-(upperTrace f x:ℝ)) + (∫ x, (upperTrace f x:ℝ)) -
      (∫ x in Ioo q₀ L, traceCharge f x) = 1 - aCut f*(upperCut f-q f) := by
    have he : 1 - aCut f*(upperCut f-q f) = (∫ _ : I, (1:ℝ)) - (∫ _ in Ioo q₀ L, aCut f) := by
      rw [integral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,probReal_univ,one_mul,massIoo hq]
      change _ = 1-(upperCut f-q f)*aCut f
      ring
    have hj : Integrable ((Iio q₀).indicator (fun x => 1-(upperTrace f x:ℝ))) volume :=
      (((integrable_const _).sub hi).indicator measurableSet_Iio)
    have hj' : Integrable (fun x => (Iio q₀).indicator (fun z => 1-(upperTrace f z:ℝ)) x +
        (upperTrace f x:ℝ)) volume := hj.add hi
    rw [he,← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioo,
      ← integral_indicator measurableSet_Ioo,← integral_add hj hi,
      ← integral_sub hj'
        ((traceCharge_int ha).indicator measurableSet_Ioo),
      ← integral_sub (integrable_const _) ((integrable_const _).indicator measurableSet_Ioo)]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne q₀,volume.ae_ne L] with x hq' hl
    rcases lt_or_gt_of_ne hq' with hx|hx
    · have h₀ : x ∉ Ioo q₀ L := fun e => hx.not_ge e.1.le
      rw [indicator_of_mem (show x ∈ Iio q₀ from hx),indicator_of_notMem h₀,
        indicator_of_notMem h₀]
      ring
    rw [indicator_of_notMem (show x ∉ Iio q₀ from not_lt.mpr hx.le)]
    rcases lt_or_gt_of_ne hl with hL|hL
    · have h₀ : x ∈ Ioo q₀ L := ⟨hx,hL⟩
      have he := (upper_le_plateau f).trans (projection_rank hf ha h hn
        ((min_le_left _ _).trans_lt hx))
      rw [indicator_of_mem h₀,indicator_of_mem h₀,traceCharge,max_eq_left (sub_nonneg.mpr he)]
      unfold aCut
      ring
    have h₀ : x ∉ Ioo q₀ L := fun e => hL.not_ge e.2.le
    rw [indicator_of_notMem h₀,indicator_of_notMem h₀,upper_after_cut ha (show upperCut f < (x:ℝ) from hL)]
    simp
  unfold q₀ at hm
  linarith only [hm]

theorem PositiveProjection.contraction {e X : I} (p : PositiveProjection f e X) (h : Selected f) :
    KI f + KH f - upperExtra f - upperExtra (flipOuter f) =
      2-aCut f-bCut f+(aCut f)^2+(bCut f)^2+aCut f*bCut f+q f*t f+
        (u f*(q f-bCut f) - (∫ x in Ioo (bRank f) (lowerCut f), width f x)) := by
  have hL := trace_contract h.meas h.alt h.min p.positive
  have hR := trace_contract (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min) (flip_plateau_pos p.positive)
  have hr : (∫ x in Iio (lowerCut (flipOuter f)), traceCharge (flipOuter f) x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact max_eq_right (sub_nonpos.mpr ((p.caps.2 x hx).trans (sub_le_comm.mp p.orient.2.le)))
  rw [hr] at hR
  have hq : bRank f ≤ lowerCut f := p.orient.2.le
  have hl : (∫ x in Iio (bRank f), traceCharge f x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx =>
      max_eq_right (sub_nonpos.mpr (p.r_before h x hx)))
  have he : (∫ x in Ioo (bRank f) (lowerCut f), traceCharge f x) =
      ∫ x in Ioo (bRank f) (lowerCut f), width f x - (upperCut f-q f) := by
    apply setIntegral_congr_ae measurableSet_Ioo
    filter_upwards [width_trace h.meas h.alt h.min] with x hx
    intro he
    rw [traceCharge,max_eq_left (sub_nonneg.mpr (p.r_after h x he.1)),hx he.2]
    ring
  rw [initial_split (traceCharge_int h.alt) hq,hl,he,integral_sub
    (width_int h.meas h.alt).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,massIoo hq] at hL
  unfold KI KH u t q bRank bCut aCut at *
  linarith only [hL,hR]

#print axioms PositiveProjection.contraction
end Colouring.Continuum
