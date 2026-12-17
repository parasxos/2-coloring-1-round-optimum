module

public import TreeWeightedEdges
public import TreeWeightedPremium
public import StrictPlateauLayer
public import SharpProjectionTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I}


/-! W10. The central double integral only sees the true projections.
The two upper-trace lengths still bound each inverse. -/

def localGain (f:Rule) (r:I) (x y:I) :=
  max (inverseTrace f x+inverseTrace (flipOuter f) y-1-r) 0

lemma gain_box (f:Rule) (r x y:I) : localGain f r x y∈Icc (0:ℝ) 1 :=
  ⟨le_max_right _ _,max_le (by
    linarith only [show inverseTrace f x ≤ 1 from measureReal_le_one,
      show inverseTrace (flipOuter f) y ≤ 1 from measureReal_le_one,r.2.1]) zero_le_one⟩

lemma gain_int (f:Rule) (r x:I) : Integrable (localGain f r x) volume :=
  int_unit (show Monotone (localGain f r x) from fun _ _ h => max_le_max
    (sub_le_sub_right (sub_le_sub_right (add_le_add_right ((inverse_mono _ ) h) _) _) _) le_rfl).measurable
    (gain_box f r x)

lemma gain_avg (f:Rule) (r:I) : Integrable (fun x => ∫ y,localGain f r x y) volume := by
  have hm : Monotone (fun x => ∫ y,localGain f r x y) := by
    intro x y he
    exact integral_mono (gain_int ..) (gain_int ..)
      (fun z => max_le_max (sub_le_sub_right (sub_le_sub_right
        (add_le_add_left (inverse_mono f he) _) _) _) le_rfl)
  refine int_unit hm.measurable ?_
  intro x
  refine ⟨integral_nonneg (fun _ => (gain_box ..).1),?_⟩
  have he := integral_mono (gain_int f r x) (integrable_const 1) (fun y => (gain_box f r x y).2)
  simpa only [integral_const,probReal_univ,one_smul] using he

lemma weighted_product (hf:Measurable f) (ha:Alternating f) (hs:OneAtTies (1-(r:ℝ)) f) :
    upperProduct r f ≤ plateauLength f*
      ((∫ y in Ioi (plateauRank (flipOuter f)),inverseTrace (flipOuter f) y)-
        plateauLength (flipOuter f)*((r:ℝ)+topLength f)) := by
  let k := flipOuter f
  let F : I→ℝ := fun y => inverseTrace k y-((r:ℝ)+topLength f)
  let A := Ioi (plateauRank f)
  let B := Ioi (plateauRank k)
  have ih : Integrable F volume := (inverse_integrable k).sub (integrable_const _)
  have he : upperProduct r f ≤ ∫ x,A.indicator (fun _ => ∫ y in B,F y) x := by
    rw [upperProduct,← top_layer ha r]
    refine integral_mono_ae (gain_avg f r)
      ((integrable_const _).indicator measurableSet_Ioi) ?_
    have hv := inv_limits (flipOuter_meas hf) (flipOuter_alt ha) hs.flip
    filter_upwards [ae_fwd (top_sign hf ha hs),volume.ae_ne (plateauRank f),
      volume.ae_ne (1:I)] with x hx hn h₀
    rcases hn.lt_or_gt with h|h
    · rw [indicator_of_notMem (show x∉A from h.not_gt)]
      refine le_of_eq (integral_eq_zero_of_ae ?_)
      filter_upwards [hx,volume.ae_ne (1:I)] with y hy hs'
      have hn := (plateau_before_cut ha (x:=x) h y (lt_of_le_of_ne y.2.2 hs')).ne
      have hh := lt_of_not_ge (mt hy.mpr hn)
      exact max_eq_right (by linarith only [hh])
    rw [indicator_of_mem (show x∈A from h),← integral_indicator (show MeasurableSet B from measurableSet_Ioi)]
    refine integral_mono_ae (gain_int f r x) (ih.indicator measurableSet_Ioi) ?_
    filter_upwards [hx,hv,volume.ae_ne (plateauRank k)] with y hy hi hn
    rcases hn.lt_or_gt with hv|hv
    · rw [indicator_of_notMem (show y∉B from hv.not_gt)]
      have hn : threshold f (x,y)≠1 := (plateau_before_cut (flipOuter_alt ha) (x:=y) hv x
        (lt_of_le_of_ne x.2.2 h₀)).ne
      have hh := lt_of_not_ge (mt hy.mpr hn)
      exact (max_eq_right (by linarith only [hh])).le
    rw [indicator_of_mem (show y∈B from hv)]
    have hi' : (r:ℝ)+topLength f ≤ inverseTrace k y := hi.2 hv
    have hu := le_upper_cut (f:=f) (x:=x) (lt_of_le_of_ne x.2.2 h₀)
    unfold F
    exact max_le (by unfold k topLength;linarith only [hu]) (sub_nonneg.mpr hi')
  rw [integral_indicator (show MeasurableSet A from measurableSet_Ioi),setIntegral_const,
    smul_eq_mul,length] at he
  unfold F at he
  rw [integral_sub (inverse_integrable _).integrableOn (integrable_const _),
    setIntegral_const,smul_eq_mul,length] at he
  exact he

#print axioms weighted_product
end Colouring.Continuum.WeightedLayer
