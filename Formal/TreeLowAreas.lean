module

public import TreeLowActions

@[expose] public section


/-! F04. Pair areas after collapse and insertion. The only remaining
width error on the left lies on the extra interval. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {s : I} {τ : ℝ}

def strip (f : Rule) : Set (I × I) :=
  {p | t f ≤ p.1 ∧ p.1 < q f ∧ q f < p.2 ∧ upperTrace f p.1 < p.2}

lemma strip_meas (ha : Alternating f) : MeasurableSet (strip f) :=
  (measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (f:=fun p : I × I => upperTrace f p.1) (g:=Prod.snd)
          ((upperTrace_mono ha).measurable.comp measurable_fst) measurable_snd)))

lemma width_strip (a : Onset τ f) :
    (∫ x in Ico (t f) (q f), width f x) = area f-commonArea f := by
  have he : Iio (q f) = Iio (t f) ∪ Ico (t f) (q f) := by
    ext x
    simp only [mem_Iio,mem_union,mem_Ico]
    exact ⟨fun h => (lt_or_ge x (t f)).imp_right fun h' => ⟨h',h⟩,
      fun h => h.elim (fun h' => h'.trans_le a.orient) And.right⟩
  have hd : Disjoint (Iio (t f)) (Ico (t f) (q f)) :=
    disjoint_left.mpr fun _ h h' => (show _ < _ from h).not_ge h'.1
  change _ = (∫ x in Iio (q f), width f x) - ∫ x in Iio (t f), width f x
  rw [he,setIntegral_union hd measurableSet_Ico (width_int a.meas a.alt).integrableOn
    (width_int a.meas a.alt).integrableOn,add_sub_cancel_left]

lemma len_strip (a : Onset τ f) :
    volume.real (Ico (t f) (q f)) = (q f:ℝ)-t f := by
  rw [measureReal_def,unitInterval.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (show (t f:ℝ) ≤ q f from a.orient))]

lemma strip_area (a : Onset τ f) :
    volume.real (strip f) = ((q f:ℝ)-t f)*(1-(q f:ℝ)) - (area f-commonArea f) := by
  have hm := strip_meas a.alt
  have hi : Integrable ((strip f).indicator (1 : I × I → ℝ)) volume :=
    (integrable_const 1).indicator hm
  have he : volume.real (strip f) = ∫ x in Ico (t f) (q f), 1-(q f:ℝ)-width f x := by
    rw [← integral_indicator_one hm,Measure.volume_eq_prod,integral_prod _ hi,
      ← integral_indicator measurableSet_Ico]
    apply integral_congr_ae
    filter_upwards [volume.ae_ne (0:I),a.inverse_widths.1] with x hx hw
    by_cases h : x ∈ Ico (t f) (q f)
    · have hq := lowerCut_le_upperTrace f (lt_of_le_of_ne x.2.1 hx.symm)
      have hs : (fun y => (strip f).indicator (1 : I × I → ℝ) (x,y)) =
          (Ioi (upperTrace f x)).indicator (1 : I → ℝ) := by
        funext y
        by_cases hy : upperTrace f x < y
        · exact (indicator_of_mem (show (x,y) ∈ strip f from
            ⟨h.1,h.2,lt_of_le_of_lt hq hy,hy⟩) _).trans
            (indicator_of_mem (show y ∈ Ioi (upperTrace f x) from hy) (1 : I → ℝ)).symm
        rw [indicator_of_notMem (show (x,y) ∉ strip f from fun e => hy e.2.2.2),
          indicator_of_notMem (show y ∉ Ioi (upperTrace f x) from hy)]
      rw [indicator_of_mem h,hs,integral_indicator_one measurableSet_Ioi,
        measureReal_def,unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f x).2.2),hw h.2]
      unfold q
      ring
    rw [indicator_of_notMem h]
    apply integral_eq_zero_of_ae
    filter_upwards with y
    exact indicator_of_notMem (show (x,y) ∉ strip f from fun e => h ⟨e.1,e.2.1⟩) _
  rw [he,integral_sub (integrable_const _) (width_int a.meas a.alt).integrableOn,
    setIntegral_const,smul_eq_mul,len_strip a,width_strip a]

lemma exL_area (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ p in exL f s, lowWeight f s α p.1*lowWeight f s α p.2) =
      (q f:ℝ)*(1-(q f:ℝ))-(area f-commonArea f)+(1-(q f:ℝ))*α := by
  let A := Iio s ×ˢ Ioi (q f)
  have he : exL f s = A ∪ strip f := rfl
  have hd : Disjoint A (strip f) :=
    disjoint_left.mpr fun _ h h' => (lt_trans h.1 (t_above a hs)).not_ge h'.1
  have ih := (bLowWeight f s α).int
  have hp : Integrable (fun p : I × I => lowWeight f s α p.1*lowWeight f s α p.2) volume := ih.mul_prod ih
  have hx : (∫ p in strip f, lowWeight f s α p.1*lowWeight f s α p.2) =
      volume.real (strip f) := by
    have hc : (∫ p in strip f, lowWeight f s α p.1*lowWeight f s α p.2) =
        ∫ _ in strip f, (1:ℝ) := by
      apply setIntegral_congr_fun (strip_meas a.alt)
      intro p h
      dsimp only
      rw [lowWeight_high a hs α h.1,
        lowWeight_high a hs α (le_trans a.orient (le_of_lt h.2.2.1)),mul_one]
    rw [hc,setIntegral_const,smul_eq_mul,mul_one]
  erw [he,setIntegral_union hd (strip_meas a.alt) hp.integrableOn hp.integrableOn,
    hx,strip_area a,Measure.volume_eq_prod,setIntegral_prod_mul (lowWeight f s α) (lowWeight f s α),
    lowWeight_start a hs,lowWeight_tail a hs α a.orient]
  ring

lemma exR_area (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ p in exR f s, lowWeight f s α p.1*lowWeight f s α p.2) =
      (t f:ℝ)*(1-(t f:ℝ))+(1-(t f:ℝ))*α := by
  rw [exR,Measure.volume_eq_prod,setIntegral_prod_mul (lowWeight f s α) (lowWeight f s α),
    lowWeight_start a hs,lowWeight_tail a hs α le_rfl]
  ring

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.exL_area
#print axioms Colouring.Continuum.Collapse.exR_area
