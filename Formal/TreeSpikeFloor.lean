module

public import TreeSpikeData

@[expose] public section


/-! A06. The all-incoming ordered trial and the stronger floor of the
actual full terminal class. The omitted cost uses only first ranks
below the common initial length. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau Hessian

variable {f g : Rule} {e X s m x y r : I}

lemma incoming_charge (hf : Measurable f) (h : IncomingTest 1 f (x,y))
    (cap : ∀ᵐ i : I, (inDeg f (i,x):ℝ) ≤ 1 - (r:ℝ)) :
    Hessian.charge f x y ≤ (1-(inDeg f (x,y):ℝ))*((outDeg f (x,y):ℝ)-(r:ℝ)) := by
  let c := 1-(r:ℝ)
  let B := fun i => W f i x y
  let R := fun i => N f i x
  have hb : Collapse.Bounded B := (Collapse.bbits hf).comp
    (show Measurable (fun i : I => (i,x,y)) by fun_prop)
  have hr : Collapse.Bounded R := (N_bd hf).comp
    (show Measurable (fun i : I => (i,x)) by fun_prop)
  have hw : (∫ i, R i-B i*R i) ≤ ∫ i, c-B i*c := by
    refine integral_mono_ae (hr.sub (hb.mul hr)).int
      ((Collapse.Bounded.const c).sub (hb.mul (Collapse.Bounded.const c))).int ?_
    filter_upwards [cap] with i hi
    have hu : B i ≤ 1 := (bits_bounds _ _).2
    have hv : R i ≤ c := hi
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hu)]
  rw [integral_sub hr.int (hb.mul hr).int,integral_sub (integrable_const _) (hb.int.mul_const c),
    integral_mul_const,integral_const,probReal_univ,one_smul,
    show (∫ i, B i) = N f x y from N_integral hf x y] at hw
  change 1-(∫ i, R i) ≤ 1*(N f x y + D f x y)-N f x y * D f x y -
    (∫ i, B i * R i) - Hessian.charge f x y at h
  change _ ≤ (1-N f x y)*(D f x y-(r:ℝ))
  unfold c at hw
  linarith only [h,hw]

lemma omitted_cost {x i r : I} (_h : 0 < i)
    (hz : ∀ᵐ z, z < r → f (z,i,x) ≠ true) :
    (inDeg f (i,x):ℝ) ≤ 1-(r:ℝ) := by
  have hc : {z : I | f (z,i,x) = true} ≤ᵐ[volume] Ici r := by
    filter_upwards [hz] with z hp hb
    exact le_of_not_gt fun h' => hp h' hb
  have hv := len_ae hc
  rw [measureReal_def volume (Ici r),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr r.2.2)] at hv
  exact hv

lemma FlatLow.in_cap (a : FlatLow f r) (hx : x < lowerCut f) :
    ∀ᵐ i : I, (inDeg f (i,x):ℝ) ≤ 1 - (r:ℝ) := by
  filter_upwards [volume.ae_ne (0:I)] with i hi
  have hp : (0:I) < i := lt_of_le_of_ne i.2.1 hi.symm
  refine omitted_cost hp (Eventually.of_forall fun z hz hb => hp.not_ge ?_)
  exact (threshold_of_bit a.alt hb).trans_eq (a.low_zero hz hx)

namespace Endpoint
variable (a : Endpoint f g e X s m)
include a

theorem spike_charge :
    ∀ᵐ p : I×I, p.1 < lowerCut g → Hessian.charge g p.1 p.2 ≤
      (1-(inDeg g p:ℝ))*((outDeg g p:ℝ)-(firstLow f:ℝ)) := by
  have ho : Optimal (2-2*(1:ℝ)) g := by
    norm_num
    exact fun u hu => a.term.sel.min.1 u hu.nullMeasurable
  filter_upwards [incoming_of_ordered a.term.sel.meas ho] with p hp l
  exact incoming_charge a.term.sel.meas hp (a.firstLow_term.in_cap l)

theorem terminal_D :
    ∀ᵐ w : I, lowerCut g < w → ∀ᵐ z : I, bCut f ≤ D g w z := by
  have he := (show MeasurePreserving
    (fun p : (I × I) × I => (p.1.1,p.1.2,p.2)) volume volume from
      volume_preserving_prodAssoc).quasiMeasurePreserving.ae a.term.bitR
  rw [Measure.volume_eq_prod] at he
  have hh := Measure.ae_ae_of_ae_prod he
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh] with w hw l
  have hm : upperCut g < (w:ℝ) := by rw [a.upper,a.pin,← a.q_eq]; exact l
  have ht := upper_after_cut a.term.sel.alt hm
  filter_upwards [hw,volume.ae_ne (1:I)] with z hz hn
  have hc : Ioi m ≤ᵐ[volume] {y | g (w,z,y) = true} := by
    filter_upwards [hz] with y hy hl
    exact (hy hl).mpr (ht.symm ▸ (show z < 1 from lt_of_le_of_ne z.2.2 hn))
  have hv := len_ae hc
  rw [measureReal_def volume (Ioi m),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr m.2.2)] at hv
  rw [show bCut f = 1-(m:ℝ) from by rw [a.top]; rfl]
  exact hv

theorem terminal_charge :
    ∀ᵐ p : I×I, lowerCut g < p.2 → bCut f*(outDeg g p:ℝ) ≤ Hessian.charge g p.1 p.2 := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae a.terminal_D] with p hp l
  have hf := a.term.sel.meas
  have hw := (Collapse.bbits hf).comp (show Measurable (fun z : I => (p.1,p.2,z)) by fun_prop)
  have hd := (D_bd hf).comp (show Measurable (fun z : I => (p.2,z)) by fun_prop)
  change bCut f*D g p.1 p.2 ≤ _
  rw [← D_integral hf,← integral_const_mul]
  refine integral_mono_ae (hw.int.const_mul _) (hw.mul hd).int ?_
  filter_upwards [hp l] with z hz
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left hz (bits_bounds _ _).1

#print axioms terminal_charge
end Endpoint
end Colouring.Continuum
