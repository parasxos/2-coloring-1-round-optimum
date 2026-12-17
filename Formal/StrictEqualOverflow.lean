module

public import StrictEqualArea

@[expose] public section


/-! E02. The full overflow is bounded by the product of the two areas.
An atom at the clipping threshold has no effect on the estimate. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

variable {f : Rule}
namespace ZPlateau

lemma u_flip (f : Rule) : u (flipOuter f) = u f := by
  change 1-t f-q f = 1-q f-t f
  ring

def extra (f : Rule) (i : I) := max (width f i-u f) 0

lemma extra_int (hf : Measurable f) (ha : Alternating f) : Integrable (extra f) volume :=
  ((width_int hf ha).sub (integrable_const _)).sup (integrable_const 0)

lemma extra_eq (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    (∫ i in Iio (lowerCut f), extra f i) = overflow f := by
  apply setIntegral_congr_ae measurableSet_Iio
  filter_upwards [width_trace hf ha h] with i hi
  intro l
  unfold extra
  rw [hi l]
  congr 1
  unfold u t q
  ring

lemma tail_area (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    tailMass f*u f ≤ area f := by
  let L := {i | i < lowerCut f ∧ edge f < upperTrace f i}
  have hm : MeasurableSet L := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono ha).measurable.subtype_val)
  have he : (∫ i in Iio (lowerCut f), L.indicator (fun _ => u f) i) ≤ area f := by
    refine setIntegral_mono_on_ae ((integrable_const _).indicator hm).integrableOn
      (width_int hf ha).integrableOn measurableSet_Iio ?_
    filter_upwards [width_trace hf ha h,width_range hf ha h] with i hi hi'
    intro l
    by_cases hL : i ∈ L
    · rw [indicator_of_mem hL,hi l,u_edge]
      exact sub_le_sub_right (show (edge f:ℝ) ≤ upperTrace f i from hL.2.le) _
    · rw [indicator_of_notMem hL]
      exact (hi' l).1
  have sub : L ⊆ Iio (lowerCut f) := fun _ h' => h'.1
  rw [setIntegral_indicator hm,inter_eq_self_of_subset_right sub,setIntegral_const,smul_eq_mul] at he
  exact he

lemma overflow_product (h : Selected f) :
    overflow f*(u f)^2 ≤ area f*area (flipOuter f) := by
  have r := tail_area (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min)
  rw [u_flip] at r
  apply (mul_le_mul_of_nonneg_right h.overflow_control.2 (sq_nonneg _)).trans
  rw [sq,mul_mul_mul_comm]
  exact mul_le_mul (tail_area h.meas h.alt h.min) r
    (mul_nonneg measureReal_nonneg (upos h).le) (area_nonneg h.meas h.alt h.min)

private lemma extra_point {a b k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ k) :
    k*max (a+b-k) 0 ≤ a*b+k*(max (a-k) 0+max (b-k) 0) := by
  rcases le_total (a+b-k) 0 with e|e
  · rw [max_eq_right e,mul_zero]
    exact add_nonneg (mul_nonneg ha hb)
      (mul_nonneg hk (add_nonneg (le_max_right _ _) (le_max_right _ _)))
  rw [max_eq_left e]
  have z := mul_nonneg hk (show 0 ≤ max (a-k) 0 + max (b-k) 0 from
    add_nonneg (le_max_right _ _) (le_max_right _ _))
  rcases le_total a k with ha'|ha'
  · rcases le_total b k with hb'|hb'
    · linarith only [z,mul_nonneg (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')]
    · linarith only [mul_nonneg ha (sub_nonneg.mpr hb'),
        mul_le_mul_of_nonneg_left (le_max_left (b-k) 0) hk,
        mul_nonneg hk (le_max_right (a-k) 0)]
  · linarith only [mul_nonneg hb (sub_nonneg.mpr ha'),
      mul_le_mul_of_nonneg_left (le_max_left (a-k) 0) hk,
      mul_nonneg hk (le_max_right (b-k) 0)]

lemma penalty_truncated (h : Selected f) :
    u f * penalty f 1 ≤ area (flipOuter f)*area f + u f*(t f*overflow f+q f*overflow f) := by
  have hf := flipOuter_meas h.meas
  have ha := flipOuter_alt h.alt
  have hm := flipOuter_minimal h.meas h.min
  have ia := width_int h.meas h.alt
  have ib := width_int hf ha
  have ie := extra_int h.meas h.alt
  have if' := extra_int hf ha
  have ix : Integrable (fun p : I × I => extra f p.2+extra (flipOuter f) p.1) volume :=
    (ie.comp_snd volume).add (if'.comp_fst volume)
  have hh : (∫ p in lowRect f, u f*penFn f 1 p) ≤
      ∫ p in lowRect f, width (flipOuter f) p.1*width f p.2 +
        u f*(extra f p.2+extra (flipOuter f) p.1) := by
    refine setIntegral_mono_on_ae ((pen_int h.meas h.alt 1).const_mul _).integrableOn
      ((ib.mul_prod ia).add (ix.const_mul _)).integrableOn (lowRect_meas _) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
        (width_range hf ha hm),
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
        (width_range h.meas h.alt h.min)] with p hp hq
    intro l
    rw [pen_value,widthSum,extra,extra,u_flip,mul_comm (width (flipOuter f) p.1)]
    exact extra_point (hq l.2).1 (hp l.1).1 (upos h).le
  erw [integral_const_mul,pen_rect h.meas h.alt,
    integral_add (ib.mul_prod ia).integrableOn (ix.const_mul _).integrableOn,
    integral_const_mul,rect_add f ie if',extra_eq h.meas h.alt h.min,extra_eq hf ha hm,
    ← h.overflow_control.1,lowRect,setIntegral_prod_mul] at hh
  exact hh

end ZPlateau

theorem Selected.penalty_product (h : Selected f) :
    penalty f 1 * (u f)^2 ≤ area f*area (flipOuter f) := by
  have hu := upos h
  have h₁ := mul_le_mul_of_nonneg_left (penalty_truncated h) hu.le
  have h₂ := mul_le_mul_of_nonneg_left (overflow_product h) (add_nonneg (qpos h).le (tpos h).le)
  unfold u at *
  linarith only [h₁,h₂]

#print axioms Selected.penalty_product
end Colouring.Continuum
