module

public import StrictStripeTrial

@[expose] public section


/-! A03. Bound the total cost of the reset by the opposite integrated
width and the gap. This form only needs the post-Hessian low square. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian ZPlateau
variable {f : Rule} {s b y : I}

lemma peak (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hs : 2*(s:ℝ) ≤ 1) :
    ∀ᵐ p : Pair, p.1<s → s<p.2 → D f p.1 p.2 ≤ 1-(s:ℝ) := by
  have hr : ∀ᵐ p : T, f p = true ↔ incident f p < 1 := by
    simpa only [zero_div,sub_zero] using strict_response hf h
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.1.2,p.2)) volume volume :=
    volume_preserving_prodAssoc
  have hp := mp.quasiMeasurePreserving.ae
    (Removal.no_peak_of ha (hr.mono fun _ he => he.mp) (s:=s) (by linarith only [hs]))
  rw [Measure.volume_eq_prod] at hp
  filter_upwards [Measure.ae_ae_of_ae_prod hp] with p hp l r
  have he : {z | f (p.1,p.2,z)=true} ≤ᵐ[volume] Ioi s := by
    filter_upwards [hp] with z hz ht
    exact lt_of_not_ge (fun e => r.not_ge (hz ht l.le e))
  have hh := len_ae he
  rwa [measureReal_def volume (Ioi _),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr s.2.2)] at hh

lemma excess_cap (a : FlatLow f s) (h : lowerCut f ≤ lowerCut (flipOuter f))
    (hz : Square f (lowerCut f)) :
    ∀ᵐ b, b<lowerCut f → ∀ y, lowerCut f<y →
      D f b y ≤ 1-q f → (∫ z in pay f y, t f-D f y z) ≤ t f^2 + area (flipOuter f) →
      excess f b y ≤ t f*(t f-q f)+area (flipOuter f)+(1-2*q f)*width (flipOuter f) b := by
  filter_upwards [square_cap a.alt hz,spectator a.flip.meas a.flip.alt a.flip.opt,
    width_trace a.flip.meas a.flip.alt a.flip.opt,width_range a.flip.meas a.flip.alt a.flip.opt]
    with b hb hs hw hr l y u hd hm
  have H := l.trans_le h
  have hn : 1-N f b y ≤ t f+width (flipOuter f) b := by
    rw [hw H]
    change 1-N f b y ≤ t f+((upperTrace (flipOuter f) b:ℝ)-t f)
    have h₀ : 1-(upperTrace (flipOuter f) b:ℝ) ≤ N f b y :=
      (hs H y (lt_of_le_of_lt (lowerCut f).2.1 u)).2
    linarith only [h₀]
  have hw' := (hr H).1
  have ht : q f ≤ t f := h
  have hh := (charge_lower a.meas b y).trans hm
  have he : excess f b y + charge f b y ≤ (1-N f b y)*(D f b y-q f) :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (excess_le a.meas a.alt l u.le (hb l))
  rcases le_total (q f) (D f b y) with hd'|hd'
  · have hh' := mul_le_mul hn (show D f b y-q f ≤ D f b y-q f from le_rfl)
      (sub_nonneg.mpr hd') ((sub_nonneg.mpr (show N f b y ≤ 1 from measureReal_le_one)).trans hn)
    linarith only [hh',hh,he,mul_le_mul_of_nonneg_right hd hw']
  have hg : 0 ≤ charge f b y := integral_nonneg fun z =>
    mul_nonneg (bits_bounds f _).1 (outDeg f _).2.1
  have h₀ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (show N f b y ≤ 1 from measureReal_le_one))
      (sub_nonpos.mpr hd')
  exact (show excess f b y ≤ 0 by linarith only [he,hg,h₀]).trans (add_nonneg
        (add_nonneg (mul_nonneg (lowerCut (flipOuter f)).2.1 (sub_nonneg.mpr h))
          (area_nonneg a.flip.meas a.flip.alt a.flip.opt))
        (mul_nonneg (by linarith only [a.gap,ht,show q f+t f<1 from a.gap]) hw'))

theorem cost_bound (a : FlatLow f s)
    (hi : ∀ᵐ p:T, p.2.2 < s → (f p = true ↔ p.2.1 < lowerTrace (flipOuter f) p.1))
    (h : lowerCut f ≤ lowerCut (flipOuter f)) (hz : Square f (lowerCut f)) :
    ∀ᵐ y, lowerCut f<y → (∫ p, profit f y (lowerCut f) p) ≤
      q f*t f*(t f-q f)+(1-q f)*area (flipOuter f) := by
  have ht : q f ≤ t f := h
  have hh : 2*q f ≤ 1 := by linarith only [ht,show q f+t f<1 from a.gap]
  have mp : MeasurePreserving (Prod.swap : Pair → Pair) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae (peak a.meas a.alt a.opt hh)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [trial_cap a hi,Measure.ae_ae_of_ae_prod he,
    profit_le a.meas (minimal_best a.meas a.opt) (lowerCut f)] with y hy hp hu l
  let c := t f*(t f-q f)+area (flipOuter f)
  have ik : Bounded (fun b => excess f b y) :=
    ((K_bd a.meas).comp (measurable_id.prodMk measurable_const)).sub
      ((Bounded.const 1).sub ((N_bd a.meas).comp measurable_swap).row)
  have iw := width_int a.flip.meas a.flip.alt
  have ic : IntegrableOn (fun b => c+(1-2*q f)*width (flipOuter f) b)
      (Iio (lowerCut f)) volume :=
    ((integrable_const c).add (iw.const_mul _)).integrableOn
  have hw : (∫ b in Iio (lowerCut f), width (flipOuter f) b) ≤ area (flipOuter f) :=
    setIntegral_mono_set (μ:=volume) iw.integrableOn
      ((ae_restrict_iff' measurableSet_Iio).mpr
        ((width_range a.flip.meas a.flip.alt a.flip.opt).mono fun _ hz h' => (hz h').1))
      (Eventually.of_forall fun _ h' => lt_of_lt_of_le h' h)
  refine hu.trans ((setIntegral_mono_on_ae ik.int.integrableOn ic measurableSet_Iio ?_).trans ?_)
  · filter_upwards [excess_cap a h hz,hp] with b hb hb' l'
    exact hb l' _ l (hb' l' l) (hy l)
  rw [integral_add (integrable_const _) (iw.const_mul _).integrableOn,
    integral_const_mul,setIntegral_const,smul_eq_mul,massIio]
  change q f*c+ _ ≤ _
  unfold c
  linarith only [mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr hh)]

#print axioms cost_bound
end Colouring.Continuum.Stripe
