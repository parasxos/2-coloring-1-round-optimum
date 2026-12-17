module

public import StrictStripeExcess

@[expose] public section


/-! A03. Use the actual initial interval for the low comparison.
The outgoing comparison set is selected by a measurable price test. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian ZPlateau
variable {f : Rule} {s b y : I}

def pay (f : Rule) (y : I) := {z | D f y z < t f}

lemma trial (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ p : Pair,
    (∫ z in pay f p.2, t f-D f p.2 z) ≤ excess f p.1 p.2 +
      ∫ x in Iio (lowerCut (flipOuter f)), 1-N f x p.1 := by
  let U := Iio (lowerCut (flipOuter f))
  have ho : Optimal (2-2*(1:ℝ)) f := by
    norm_num
    exact fun g hg => h.1 g hg.nullMeasurable
  have he := ordered_response hf ho (fun _ => Uᶜ)
    (fun p => pay f p.2) (measurableSet_Iio.compl.preimage measurable_snd)
    (measurableSet_lt ((D_bd hf).meas.comp (measurable_fst.snd.prodMk measurable_snd))
      measurable_const)
  filter_upwards [he] with p hp
  let b := p.1
  let y := p.2
  have hi : Bounded (fun x => N f x b) := (N_bd hf).comp (measurable_id.prodMk measurable_const)
  have hj : Bounded (fun z => D f y z) := (D_bd hf).comp (measurable_const.prodMk measurable_id)
  have hc : volume.real U = t f := massIio _
  rw [measureReal_compl (s:=U) measurableSet_Iio,hc,probReal_univ,one_mul,one_mul] at hp
  change 1-t f+volume.real (pay f y) - (1-t f)*volume.real (pay f y) -
    (∫ x in Uᶜ, N f x b) - (∫ z in pay f y, D f y z) ≤ N f b y + D f b y -
    N f b y * D f b y - charge (flipOuter f) y b - charge f b y at hp
  change (∫ z in pay f y, t f-D f y z) ≤ excess f b y + (∫ x in U, 1-N f x b)
  rw [integral_sub (integrable_const _) hj.int.integrableOn,
    integral_sub (integrable_const _) hi.int.integrableOn,setIntegral_const,smul_eq_mul,
    setIntegral_const,smul_eq_mul,hc,excess,base,K,← integral_add_compl (s:=U) measurableSet_Iio hi.int]
  linarith only [hp]

lemma flat_excess (a : FlatLow f s) (hb : b<s) (hy : lowerCut f<y) :
    excess f b y ≤ 0 := by
  have hw : ∀ᵐ x, W f x b y = 1 := by
    filter_upwards [volume.ae_ne (0:I)] with x hx
    exact W_one (a.low_full (lt_of_le_of_ne x.2.1 hx.symm) hb hy)
  have hn : N f b y = 1 := by rw [← N_integral a.meas,integral_congr_ae hw];simp
  have hc : charge (flipOuter f) y b = ∫ x, N f x b := by
    apply integral_congr_ae
    filter_upwards [hw] with x hx
    change W f x b y * N f x b = _
    rw [hx,one_mul]
  have hg : 0 ≤ charge f b y := integral_nonneg fun z =>
    mul_nonneg (bits_bounds f _).1 (outDeg f _).2.1
  rw [excess,K,hn,hc,base]
  linarith only [hg]

lemma trial_cap (a : FlatLow f s)
    (hi : ∀ᵐ p:T, p.2.2 < s → (f p = true ↔ p.2.1 < lowerTrace (flipOuter f) p.1)) :
    ∀ᵐ y, lowerCut f < y →
      (∫ z in pay f y, t f-D f y z) ≤ t f^2 + area (flipOuter f) := by
  have he := trial a.meas a.opt
  have mp : MeasurePreserving (Prod.swap : Pair → Pair) volume volume :=
    Measure.measurePreserving_swap
  have hd := mp.quasiMeasurePreserving.ae (initial_deg a hi)
  rw [Measure.volume_eq_prod] at he hd
  obtain ⟨b,_,hb,ht,hb'⟩ := regular_between (show (0:ℝ) ≤ 0 from le_rfl)
    (show (0:ℝ)<s from a.pos) s.2.2
    ((Measure.ae_ae_of_ae_prod he).and (Measure.ae_ae_of_ae_prod hd))
  have hx : (∫ x in Iio (lowerCut (flipOuter f)), 1-N f x b) = t f^2+area (flipOuter f) := by
    have eq : (∫ x in Iio (lowerCut (flipOuter f)), 1-N f x b) =
        ∫ x in Iio (lowerCut (flipOuter f)), t f+width (flipOuter f) x := by
      apply setIntegral_congr_ae measurableSet_Iio
      filter_upwards [hb',width_trace a.flip.meas a.flip.alt a.flip.opt] with x hx hu l
      have hv : N f x b = 1-(upperTrace (flipOuter f) x:ℝ) := hx l hb
      rw [hv,hu l,t]
      ring
    rw [eq,integral_add (integrable_const _) (width_int a.flip.meas a.flip.alt).integrableOn,
      setIntegral_const,smul_eq_mul,massIio,sq]
    rfl
  filter_upwards [ht] with y hy l
  exact hy.trans ((add_le_of_nonpos_left (flat_excess a hb l)).trans_eq hx)

lemma charge_lower (hf : Measurable f) (b y : I) :
    t f*D f b y-charge f b y ≤ (∫ z in pay f y, t f-D f y z) := by
  have iw : Bounded (fun z => W f b y z) := (bbits hf).comp (by fun_prop)
  have id' : Bounded (fun z => D f y z) := (D_bd hf).comp (measurable_const.prodMk measurable_id)
  have hm : MeasurableSet (pay f y) := measurableSet_lt id'.meas measurable_const
  rw [← integral_indicator hm,← D_integral hf,← integral_const_mul,charge,
    ← integral_sub (iw.int.const_mul _) (iw.mul id').int]
  apply integral_mono ((iw.int.const_mul _).sub (iw.mul id').int)
    (((integrable_const _).sub id'.int).indicator hm)
  intro z
  simp only [Pi.sub_apply]
  by_cases hz : z ∈ pay f y
  · rw [indicator_of_mem hz,Pi.sub_apply]
    have h : D f y z < t f := hz
    rcases (show W f b y z=0 ∨ W f b y z=1 from bitW _ _) with e|e <;> rw [e] <;> linarith
  rw [indicator_of_notMem hz]
  have h : t f ≤ D f y z := le_of_not_gt hz
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ W f b y z from (bits_bounds f _).1)]

#print axioms trial_cap
end Colouring.Continuum.Stripe
