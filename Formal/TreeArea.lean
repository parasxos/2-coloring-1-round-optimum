module

public import TreeBottom
public import SharpInversion
public import SharpSign
public import ContactData

@[expose] public section


/-!
C04. The exterior masses are areas over the lower cuts. The part of
the contact identity on the missing cells is concentrated on their
product rectangle. No positive lower trace is required on a full line.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def width (f : Rule) (i : I) := 1 - (lowerCut f:ℝ) - wL f i
def area (f : Rule) := ∫ i in Iio (lowerCut f), width f i
def penalty (f : Rule) (τ : ℝ) :=
  ∫ x in Iio (lowerCut (flipOuter f)), ∫ y in Iio (lowerCut f), max (τ-wL f y-wR f x) 0

def lowRect (f : Rule) := Iio (lowerCut (flipOuter f)) ×ˢ Iio (lowerCut f)

lemma lowRect_meas (f : Rule) : MeasurableSet (lowRect f) :=
  measurableSet_Iio.prod measurableSet_Iio

lemma massIio (x : I) : volume.real (Iio x) = (x:ℝ) := by
  rw [measureReal_def,unitInterval.volume_Iio,ENNReal.toReal_ofReal x.2.1]

variable {f : Rule} {τ : ℝ}

lemma wL_int (hf : Measurable f) (ha : Alternating f) : Integrable (wL f) volume :=
  (Sharp.pair_integrable (μ := (volume : Measure I)) (f := L f)
    (measurable_const.indicator (leftLow_meas hf ha)) (fun _ _ => ind_bounds _ _)).integral_prod_left

lemma wR_int (hf : Measurable f) (ha : Alternating f) : Integrable (wR f) volume :=
  wL_int (flipOuter_meas hf) (flipOuter_alt ha)

lemma width_int (hf : Measurable f) (ha : Alternating f) : Integrable (width f) volume :=
  (integrable_const _).sub (wL_int hf ha)

lemma wL_upper (hf : Measurable f) (ha : Alternating f) (i : I)
    (hc : volume.real (fullCols f) = 1 - (lowerCut f:ℝ)) :
    wL f i ≤ 1 - (lowerCut f:ℝ) := by
  have h : MeasurableSet {y | (i,y) ∈ leftLow f} :=
    (leftLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
  change (∫ y, ({y | (i,y) ∈ leftLow f} : Set I).indicator (1 : I → ℝ) y) ≤ _
  rw [integral_indicator_one h,← hc]
  exact measureReal_mono (fun _ e z hz => threshold_pos ha e.1 (e.2 z hz))

lemma wL_above (ha : Alternating f) {i : I} (hi : lowerCut f < i) : wL f i = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [volume.ae_ne (1:I)] with y hy
  have h : (i,y) ∉ leftLow f := by
    intro he
    apply hi.not_ge
    apply le_iInf
    intro x
    apply le_iInf
    intro hx
    exact (threshold_of_bit ha (he.2 x hx)).trans (threshold_le_upperTrace _ _
      (lt_of_le_of_ne (show y ≤ (1:I) from y.2.2) hy))
  exact indicator_of_notMem h _

lemma wL_support (ha : Alternating f) :
    (∫ i in Iio (lowerCut f), wL f i) = ∫ i, wL f i := by
  rw [← integral_indicator measurableSet_Iio]
  apply integral_congr_ae
  filter_upwards [volume.ae_ne (lowerCut f)] with i hi
  rcases hi.lt_or_gt with h|h
  · exact indicator_of_mem (show i ∈ Iio (lowerCut f) from h) _
  rw [indicator_of_notMem (show i ∉ Iio (lowerCut f) from h.not_gt),wL_above ha h]

lemma area_layer (hf : Measurable f) (ha : Alternating f) :
    (∫ i, wL f i) = (lowerCut f:ℝ)*(1-(lowerCut f:ℝ)) - area f := by
  unfold area width
  rw [integral_sub (integrable_const _) (wL_int hf ha).integrableOn,
    setIntegral_const,smul_eq_mul,massIio,wL_support ha,sub_sub_cancel]

private abbrev Z (f : Rule) (τ : ℝ) (p : I × I) :=
  (1-B f p.1 p.2)*(wL f p.2+wR f p.1-τ)

private lemma integrated (hf : Measurable f) (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hc : Sharp.Contact gamma τ (M (event f)) (J (event f))) :
    (∫ p, Z f τ p) = (1-τ)*((∫ y, wL f y) + ∫ x, wR f x) := by
  let C := Function.uncurry (B f)
  let A := fun p : I × I => wL f p.2
  let D := fun p : I × I => wR f p.1
  have hC : Measurable C := measurable_const.indicator (centerLow_meas hf)
  have hC' : ∀ p, C p ∈ Icc (0:ℝ) 1 := fun _ => ind_bounds _ _
  have hA : Integrable A volume := (wL_int hf ha).comp_snd volume
  have hD : Integrable D volume := (wR_int hf ha).comp_fst volume
  have hB : Integrable C volume := Sharp.pair_integrable (f := B f) hC (fun _ _ => ind_bounds _ _)
  have hmul {g : I × I → ℝ} (hg : Integrable g volume) : Integrable (fun p => C p * g p) volume := by
    refine hg.mono (hB.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
    filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs (C p),abs_of_nonneg (hC' p).1]
    exact mul_le_of_le_one_left (norm_nonneg (g p)) (hC' p).2
  have h1 := hmul hA
  have h2 := hmul hD
  have eq : Z f τ = fun p => (A p + D p - τ) + (τ*C p - (C p*A p + C p*D p)) := by
    funext p
    change (1-C p)*(A p+D p-τ) = _
    ring
  erw [eq,integral_add ((hA.add hD).sub (integrable_const τ))
      ((hB.const_mul τ).sub (h1.add h2)),
    integral_sub (hA.add hD) (integrable_const τ),integral_add hA hD,
    integral_sub (hB.const_mul τ) (h1.add h2),integral_add h1 h2,
    integral_const,probReal_univ,one_smul,integral_const_mul,
    Measure.volume_eq_prod,integral_prod _ hA,integral_prod _ hD,integral_prod _ hB,
    integral_prod _ h1,integral_prod _ h2]
  simp only [A,D,C,Function.uncurry,integral_const,probReal_univ,one_smul]
  linarith only [bottom_contact hf ha ht hu hc]

def penFn (f : Rule) (τ : ℝ) (p : I × I) := max (τ-wL f p.2-wR f p.1) 0

lemma pen_int (hf : Measurable f) (ha : Alternating f) (τ : ℝ) :
    Integrable (penFn f τ) volume := by
  have hA : Integrable (fun p : I × I => wL f p.2) volume := (wL_int hf ha).comp_snd volume
  have hD : Integrable (fun p : I × I => wR f p.1) volume := (wR_int hf ha).comp_fst volume
  exact (((integrable_const τ).sub hA).sub hD).sup (integrable_const 0)

lemma pen_rect (hf : Measurable f) (ha : Alternating f) (τ : ℝ) :
    (∫ p in lowRect f, penFn f τ p) = penalty f τ :=
  setIntegral_prod (penFn f τ) (pen_int hf ha τ).integrableOn

private lemma restrict_integral
    (hs : ∀ᵐ p : I × I, 0 < threshold f p ↔ wL f p.2 + wR f p.1 < τ)
    (hrow : ∀ x : I, lowerCut (flipOuter f) < x → x ∈ fullRows f)
    (hcol : ∀ y : I, lowerCut f < y → y ∈ fullCols f) :
    (∫ p, Z f τ p) =
      ∫ p in lowRect f, (wL f p.2+wR f p.1-τ) + penFn f τ p := by
  rw [← integral_indicator (lowRect_meas _)]
  apply integral_congr_ae
  have hx : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  have hy : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
  filter_upwards [hs,hx.quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne (0:I)),
    hy.quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne (0:I)),
    hx.quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne (lowerCut (flipOuter f))),
    hy.quasiMeasurePreserving.tendsto_ae.eventually (volume.ae_ne (lowerCut f))] with p hp hx hy hx' hy'
  have hb : p ∈ centerLow f ↔ 0 < threshold f p := by simp [centerLow,hx,hy]
  by_cases h : p ∈ lowRect f
  · rw [indicator_of_mem h]
    unfold Z penFn B ind
    by_cases hc : p ∈ centerLow f
    · have h' := hp.mp (hb.mp hc)
      rw [indicator_of_mem hc,Pi.one_apply,max_eq_left (by linarith)]
      ring
    have h' := not_lt.mp (mt (hb.trans hp).mpr hc)
    rw [indicator_of_notMem hc,max_eq_right (by linarith)]
    ring
  · have hc : p ∈ centerLow f := by
      apply hb.mpr
      by_cases h' : p.1 < lowerCut (flipOuter f)
      · exact hcol _ (lt_of_le_of_ne (le_of_not_gt (fun e => h ⟨h',e⟩)) hy'.symm) _
          (lt_of_le_of_ne p.1.2.1 hx.symm)
      exact hrow _ (lt_of_le_of_ne (le_of_not_gt h') hx'.symm) _ (lt_of_le_of_ne p.2.2.1 hy.symm)
    rw [indicator_of_notMem h]
    unfold Z B ind
    rw [indicator_of_mem hc,Pi.one_apply,sub_self,zero_mul]

private lemma rect_sum (hf : Measurable f) (ha : Alternating f) :
    (∫ p in lowRect f, (wL f p.2+wR f p.1-τ) + penFn f τ p) =
    (lowerCut (flipOuter f):ℝ)*(∫ i, wL f i) + (lowerCut f:ℝ)*(∫ i, wR f i) -
      (lowerCut (flipOuter f):ℝ)*(lowerCut f:ℝ)*τ + penalty f τ := by
  let t := lowerCut (flipOuter f)
  let q := lowerCut f
  have hA : Integrable (fun p : I × I => wL f p.2) volume := (wL_int hf ha).comp_snd volume
  have hD : Integrable (fun p : I × I => wR f p.1) volume := (wR_int hf ha).comp_fst volume
  have h1 : (∫ p in lowRect f, wL f p.2) = (t:ℝ)*(∫ i, wL f i) := by
    erw [show lowRect f = Iio t ×ˢ Iio (lowerCut f) from rfl, Measure.volume_eq_prod,
      setIntegral_prod _ hA.integrableOn]
    change (∫ _x in Iio t, ∫ y in Iio (lowerCut f), wL f y) = _
    rw [setIntegral_const,smul_eq_mul,massIio,wL_support ha]
  have h2 : (∫ p in lowRect f, wR f p.1) = (q:ℝ)*(∫ i, wR f i) := by
    rw [show lowRect f = Iio (lowerCut (flipOuter f)) ×ˢ Iio q from rfl,
      Measure.volume_eq_prod,setIntegral_prod _ hD.integrableOn]
    simp_rw [setIntegral_const,smul_eq_mul,massIio]
    rw [integral_const_mul,wR_eq,wL_support (flipOuter_alt ha)]
  have he : volume.real (lowRect f) = (t:ℝ)*(q:ℝ) := by
    rw [show lowRect f = Iio t ×ˢ Iio q from rfl,Tree.vprod,massIio,massIio]
  erw [integral_add (((hA.add hD).sub (integrable_const τ)).integrableOn)
      (pen_int hf ha τ).integrableOn,integral_sub (hA.add hD).integrableOn (integrable_const τ),
    integral_add hA.integrableOn hD.integrableOn,h1,h2,setIntegral_const,smul_eq_mul,he,pen_rect hf ha]

theorem Onset.bottom_eq (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    q*t*(1-q-t+d) - d*(q*(1-q)+t*(1-t)) =
      (t-d)*area f + (q-d)*area (flipOuter f) - penalty f τ := by
  have hc := (border a.alt a.response a.pos a.lt a.lines.1).2.2
  have hr := (border (flipOuter_alt a.alt) (flipOuter_response a.response) a.pos a.lt a.lines.2.1).2.2
  have h := integrated a.meas a.alt a.pos a.lt a.contact
  rw [restrict_integral (low_sign a.meas a.alt a.response) hr hc,
    rect_sum a.meas a.alt,wR_eq,area_layer a.meas a.alt,
    area_layer (flipOuter_meas a.meas) (flipOuter_alt a.alt)] at h
  dsimp only
  linarith only [h]

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.bottom_eq
