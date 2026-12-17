module

public import TreeCollapseReduction

@[expose] public section


/-! F03. Ordered trial with the original upper tail as incoming set
and all profitable outgoing entries. This single joint trial covers
the baseline and the strengthened loss estimates. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

variable {f : Rule} {τ : ℝ}

def merit (f : Rule) (τ : ℝ) (x y z : I) := max (τ-wR f x-Y f (y,z)) 0

def bonus (f : Rule) (τ : ℝ) (x y : I) :=
  ∫ z in Ico (t f) (q f), merit f τ x y z

def ordinary (f : Rule) (τ : ℝ) (x y : I) :=
  base f τ - ((q f:ℝ)-(1-τ))*width (flipOuter f) x -
    ((t f:ℝ)-(1-τ))*width f y - width (flipOuter f) x*width f y

lemma merit_int (hf : Measurable f) (τ : ℝ) (x y : I) :
    Integrable (merit f τ x y) volume :=
  ((integrable_const _).sub (((byOut hf).comp
    (measurable_const.prodMk measurable_id)).int)).sup (integrable_const 0)

lemma maximizing (hf : Measurable f) (τ : ℝ) (x y : I) :
    let V := {z | Y f (y,z) < τ-wR f x}
    (τ-wR f x)*volume.real V - (∫ z in V, Y f (y,z)) = ∫ z, merit f τ x y z := by
  intro V
  have hm : Measurable (fun z => Y f (y,z)) :=
    (byOut hf).meas.comp (measurable_const.prodMk measurable_id)
  have ih : Integrable (fun z => Y f (y,z)) volume :=
    ((byOut hf).comp (measurable_const.prodMk measurable_id)).int
  have hv : MeasurableSet V := measurableSet_lt hm measurable_const
  have he (z : I) : merit f τ x y z = V.indicator (fun z => τ-wR f x-Y f (y,z)) z := by
    by_cases h : Y f (y,z) < τ-wR f x
    · rw [indicator_of_mem (show z ∈ V from h),merit,max_eq_left (sub_nonneg.mpr h.le)]
    rw [indicator_of_notMem (show z ∉ V from h),merit,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  simp_rw [he]
  rw [integral_indicator hv,integral_sub (integrable_const _) ih.integrableOn,
    setIntegral_const,smul_eq_mul,mul_comm]

lemma all_trial (a : Onset τ f) :
    ∀ᵐ p : I × I, p.1 < t f → τ*wR f p.1 + (∫ z, merit f τ p.1 p.2 z) ≤ edge τ f p := by
  let U := fun p : I × I => Ioi (upperTrace (flipOuter f) p.1)
  let V := fun p : I × I => {z | Y f (p.2,z) < τ-wR f p.1}
  have hu : MeasurableSet {z : (I × I) × I | z.2 ∈ U z.1} :=
    measurableSet_lt (α := I) ((upperTrace_mono (flipOuter_alt a.alt)).measurable.comp
      measurable_fst.fst) measurable_snd
  have hv : MeasurableSet {z : (I × I) × I | z.2 ∈ V z.1} :=
    measurableSet_lt ((byOut a.meas).meas.comp (measurable_fst.snd.prodMk measurable_snd))
      (measurable_const.sub ((wR_meas a.meas a.alt).comp measurable_fst.fst))
  filter_upwards [ordered_response a.meas a.two_optimal.1 U V hu hv,
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae a.inverse_widths.2]
    with p hp hx
  intro h
  have he : volume.real (U p) = wR f p.1 := by
    have e := hx h
    unfold width at e
    unfold U
    rw [measureReal_def,unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace _ _).2.2),wR_eq]
    linarith only [e]
  have hz : (∫ z in U p, Tree.incoming (event f) (z,p.1)) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun z hz => after_zero_above (flipOuter_alt a.alt) hz 0
  have hm : (τ-wR f p.1)*volume.real (V p) - (∫ z in V p, Y f (p.2,z)) =
      ∫ z, merit f τ p.1 p.2 z := maximizing a.meas τ p.1 p.2
  rw [hz,he] at hp
  rw [← hm]
  apply le_trans _ hp
  unfold Y
  ring_nf
  exact le_rfl

lemma tail_merit (a : Onset τ f) :
    ∀ᵐ y : I, y < q f → ∀ x : I, (τ-wR f x)*wL f y + bonus f τ x y ≤
      ∫ z, merit f τ x y z := by
  filter_upwards [a.inverse_widths.1,volume.ae_ne (0:I)] with y hy hy'
  intro h x
  have eq := hy h
  unfold width at eq
  have hyq := lowerCut_le_upperTrace f (lt_of_le_of_ne y.2.1 hy'.symm)
  let u := upperTrace f y
  let S := Ioi u ∪ Ico (t f) (q f)
  have hdis : Disjoint (Ioi u) (Ico (t f) (q f)) :=
    disjoint_left.mpr fun _ h h' => h'.2.not_ge (hyq.trans (le_of_lt h))
  have hi := merit_int a.meas τ x y
  have he : (τ-wR f x)*wL f y ≤ ∫ z in Ioi u, merit f τ x y z := by
    have he' : (τ-wR f x)*wL f y = ∫ _ in Ioi u, τ-wR f x := by
      rw [setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr u.2.2),mul_comm]
      rw [show 1-(u:ℝ) = wL f y by unfold u; linarith only [eq]]
    rw [he']
    apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Ioi
    intro z hz
    have hz' : Y f (y,z) = 0 := after_zero_above a.alt hz 0
    rw [merit,hz',sub_zero]
    exact le_max_left _ _
  apply (add_le_add_left he _).trans
  unfold bonus
  rw [← setIntegral_union hdis measurableSet_Ico hi.integrableOn hi.integrableOn]
  exact setIntegral_le_integral hi (Eventually.of_forall fun _ => le_max_right _ _)

lemma ordinary_id (f : Rule) (τ : ℝ) (x y : I) :
    ordinary f τ x y = τ*wR f x + (τ-wR f x)*wL f y := by
  unfold ordinary base width t q
  rw [wR_eq]
  ring

lemma edge_trial (a : Onset τ f) :
    ∀ᵐ p : I × I, p.1 < t f → p.2 < t f →
      ordinary f τ p.1 p.2 + bonus f τ p.1 p.2 ≤ edge τ f p := by
  filter_upwards [all_trial a,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae (tail_merit a)]
    with p hp hy
  intro hx h
  rw [ordinary_id,add_assoc]
  exact (add_le_add_right (hy (h.trans_le a.orient) _) _).trans (hp hx)

end Colouring.Continuum.Collapse
#print axioms Colouring.Continuum.Collapse.edge_trial
