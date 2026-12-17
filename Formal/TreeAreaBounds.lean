module

public import TreeArea

@[expose] public section


/-!
C04. The positive part avoids each missing border, and admits a product
majorant over the low rectangle. Integration gives all three estimates
for the same pair of exterior areas.
-/

open MeasureTheory Set Filter
open scoped unitInterval

noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ}

lemma Onset.widths (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let K := 1-q-t+(1-τ)
    (∀ y, 0 ≤ width f y) ∧ (∀ x, 0 ≤ width (flipOuter f) x) ∧
    (∀ᵐ y : I, y < lowerCut f → width f y ≤ K) ∧
    (∀ᵐ x : I, x < lowerCut (flipOuter f) → width (flipOuter f) x ≤ K) := by
  obtain ⟨hl,hr,hq,ht,_,hb,hb'⟩ := a.cuts
  have he := (contact_response a.meas a.pos a.contact).2.2
  have hv : ∀ x y : I, (x:ℝ) < 1-τ → y < lowerCut (flipOuter f) →
      threshold (flipOuter f) (x,y) = 0 := fun x y h h' => hb' y x h' h
  have hf' := flipOuter_meas a.meas
  have ha' := flipOuter_alt a.alt
  refine ⟨fun y => sub_nonneg.mpr (wL_upper a.meas a.alt y hl),
    fun x => sub_nonneg.mpr (wL_upper hf' ha' x hr),?_,?_⟩
  · filter_upwards [low_cap a.meas a.alt a.pos a.lt he hb hv ht] with y hy
    intro hy'
    have h : τ-(1-(lowerCut (flipOuter f):ℝ)) ≤ wL f y := hy hy'
    unfold width
    linarith
  · filter_upwards [low_cap hf' ha' a.pos a.lt (flipOuter_strict he) hv hb hq] with x hx
    intro hx'
    have h : τ-(1-(lowerCut f:ℝ)) ≤ wL (flipOuter f) x := hx hx'
    unfold width
    linarith

def stripWeight (d : I) := (Ici d).indicator (1 : I → ℝ)

lemma strip_eval {d y : I} (h : d ≤ y) :
    (∫ x in Iio y, stripWeight d x) = (y:ℝ)-d := by
  unfold stripWeight
  rw [setIntegral_indicator measurableSet_Ici,inter_comm,Ici_inter_Iio]
  simp only [Pi.one_apply]
  rw [
    setIntegral_const,smul_eq_mul,mul_one,measureReal_def,unitInterval.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

private lemma rect_prod_bound {a b : I → ℝ} (hf : Measurable f) (ha : Alternating f)
    (ha' : Integrable a volume) (hb : Integrable b volume) {c : ℝ}
    (h : ∀ᵐ p : I × I, p ∈ lowRect f → c*penFn f τ p ≤ a p.1*b p.2) :
    c*penalty f τ ≤ (∫ i in Iio (lowerCut (flipOuter f)), a i) * ∫ i in Iio (lowerCut f), b i := by
  have hh := setIntegral_mono_on_ae ((pen_int hf ha τ).const_mul c).integrableOn
    (ha'.mul_prod hb).integrableOn (lowRect_meas f) h
  rw [← pen_rect hf ha,← integral_const_mul,Measure.volume_eq_prod,← setIntegral_prod_mul]
  exact hh

private lemma bound_point {a b k : ℝ} (ha : a ∈ Icc 0 k) (hb : b ∈ Icc 0 k) :
    max (a+b-k) 0 ≤ a ∧ max (a+b-k) 0 ≤ b ∧ k*max (a+b-k) 0 ≤ a*b := by
  refine ⟨max_le (by linarith [hb.2]) ha.1, max_le (by linarith [ha.2]) hb.1, ?_⟩
  rcases le_total (a+b-k) 0 with h|h
  · rw [max_eq_right h,mul_zero]
    exact mul_nonneg ha.1 hb.1
  · rw [max_eq_left h]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)]

private lemma pen_point (a : Onset τ f) {d : I} (hd : (d:ℝ) = 1-τ) :
    let K := 1-(lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ)+(1-τ)
    ∀ᵐ p : I × I, p ∈ lowRect f →
      penFn f τ p ≤ stripWeight d p.1 * width f p.2 ∧
      penFn f τ p ≤ width (flipOuter f) p.1 * stripWeight d p.2 ∧
      K * penFn f τ p ≤ width (flipOuter f) p.1 * width f p.2 := by
  obtain ⟨_,_,_,_,_,hl,hr⟩ := a.cuts
  obtain ⟨h0,h1,hw,hv⟩ := a.widths
  have hx : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  have hy : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
  let k := 1-(lowerCut f:ℝ)-(lowerCut (flipOuter f):ℝ)+(1-τ)
  filter_upwards [low_sign a.meas a.alt a.response,
    hx.quasiMeasurePreserving.tendsto_ae.eventually hv,
    hy.quasiMeasurePreserving.tendsto_ae.eventually hw] with p hs hV hW
  intro hp
  have he : penFn f τ p = max (width (flipOuter f) p.1 + width f p.2 - k) 0 := by
    unfold penFn width k
    rw [wR_eq]
    congr 1
    ring
  have hzero (h : threshold f p = 0) : penFn f τ p = 0 := by
    have hh : τ ≤ wL f p.2 + wR f p.1 := not_lt.mp (mt hs.mpr (by rw [h]; exact lt_irrefl _))
    exact max_eq_right (by linarith)
  have hh := bound_point (a := width (flipOuter f) p.1) (b := width f p.2) (k := k)
    ⟨h1 _,hV hp.1⟩ ⟨h0 _,hW hp.2⟩
  rw [← he] at hh
  refine ⟨?_,?_,hh.2.2⟩
  · rcases le_or_gt d p.1 with h|h
    · rw [stripWeight,indicator_of_mem (show p.1 ∈ Ici d from h),Pi.one_apply,one_mul]
      exact hh.2.1
    · rw [stripWeight,indicator_of_notMem (show p.1 ∉ Ici d from h.not_ge),zero_mul]
      exact (hzero (hl _ _ (lt_of_lt_of_eq (show (p.1:ℝ) < d from h) hd) hp.2)).le
  · rcases le_or_gt d p.2 with h|h
    · rw [stripWeight,indicator_of_mem (show p.2 ∈ Ici d from h),Pi.one_apply,mul_one]
      exact hh.1
    · rw [stripWeight,indicator_of_notMem (show p.2 ∉ Ici d from h.not_ge),mul_zero]
      exact (hzero (hr _ _ hp.1 (lt_of_lt_of_eq (show (p.2:ℝ) < d from h) hd))).le

theorem Onset.penalty_bounds (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let K := 1-q-t+d
    0 ≤ area f ∧ 0 ≤ area (flipOuter f) ∧ 0 ≤ penalty f τ ∧
    penalty f τ ≤ (t-d)*area f ∧ penalty f τ ≤ (q-d)*area (flipOuter f) ∧
    K*penalty f τ ≤ area f * area (flipOuter f) := by
  let d : I := ⟨1-τ, sub_nonneg.mpr a.lt.le,sub_le_self _ a.pos.le⟩
  have hh := pen_point a (show (d:ℝ) = 1-τ from rfl)
  have hi : Integrable (stripWeight d) volume := (integrable_const 1).indicator measurableSet_Ici
  have hl := width_int a.meas a.alt
  have hr := width_int (flipOuter_meas a.meas) (flipOuter_alt a.alt)
  have ht : d ≤ lowerCut (flipOuter f) := a.cuts.2.2.2.1.le
  have hq : d ≤ lowerCut f := a.cuts.2.2.1.le
  refine ⟨integral_nonneg a.widths.1,integral_nonneg a.widths.2.1,
    integral_nonneg (fun _ => integral_nonneg (fun _ => le_max_right _ _)),?_,?_,?_⟩
  · have h := rect_prod_bound (τ := τ) a.meas a.alt hi hl (c := 1)
      (hh.mono fun _ hx hp => by rw [one_mul]; exact (hx hp).1)
    rw [one_mul,strip_eval ht] at h
    exact h
  · have h := rect_prod_bound (τ := τ) a.meas a.alt hr hi (c := 1)
      (hh.mono fun _ hx hp => by rw [one_mul]; exact (hx hp).2.1)
    rw [one_mul,strip_eval hq,mul_comm] at h
    exact h
  · rw [mul_comm (area _)]
    exact rect_prod_bound a.meas a.alt hr hl (hh.mono fun _ hx hp => (hx hp).2.2)

end Colouring.Continuum
#print axioms Colouring.Continuum.Onset.penalty_bounds
