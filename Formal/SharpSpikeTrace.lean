module

public import SharpKernelLimit
public import StrictCrossing
public import StrictCubic

@[expose] public section


/-! A05. Restrict the true column support by the location of the
crossing. In the late case the low cubic vanishes identically. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Endpoint

open ZPlateau Hessian Intermediate
variable {f g : Rule} {e X s m W : I} (a : Endpoint f g e X s m)
include a

theorem crossing_tail (c : Crossing f W) (h : vm f < (W:ℝ)-t f) :
    spikeLength f ≤ q f-W ∧ cubic f (lowerCut (flipOuter f)) W = 0 := by
  have ht : lowerCut (flipOuter f) < W :=
    show t f < (W:ℝ) from by linarith only [h,vm_nonneg a.active.sel]
  have hs : spikes f ⊆ Ico W (lowerCut f) := by
    intro y hy
    refine ⟨le_of_not_gt fun h' => ?_,hy.1⟩
    have hh : u f-vm f < (upperTrace f y:ℝ)-q f := hy.2
    unfold u at hh
    linarith only [h,hh,c.left ht y h']
  refine ⟨(measureReal_mono hs).trans_eq (len_Ico c.hi),?_⟩
  have he : occupancy f W = 0 := by
    rw [occupancy]
    apply integral_eq_zero_of_ae
    rw [EventuallyEq,ae_restrict_iff' (lowRect_meas _)]
    filter_upwards [a.active.sel.lower_sign] with p hp hl
    have hz : p ∉ occupied f W := by
      intro hu
      have hh := (hp hl.1 hl.2).mp hu.2
      have hv : (upperTrace (flipOuter f) p.1:ℝ)-t f ≤ vm f := V_upper f hl.1
      linarith only [h,hh,hv,c.left ht p.2 hu.1]
    exact indicator_of_notMem hz _
  apply le_antisymm
  · rw [← mul_zero (W:ℝ),← he]
    exact cubic_bound a.active.sel c.hi
  exact integral_nonneg fun _ => integral_nonneg fun _ => (bits_bounds _ _).1

theorem spike_penalty : penalty f 1 ≤ spikeLength f*area (flipOuter f) := by
  have h := a.active.sel
  let G := fun p : I×I => width (flipOuter f) p.1*(spikes f).indicator (1:I→ℝ) p.2
  have hm := spikes_meas h.alt
  have hw := width_int a.common.flip.meas a.common.flip.alt
  have hi : Integrable G volume := hw.mul_prod ((integrable_const 1).indicator hm)
  have he : (∫ p in lowRect f, penFn f 1 p) ≤ ∫ p in lowRect f, G p := by
    refine setIntegral_mono_on_ae (pen_int h.meas h.alt 1).integrableOn hi.integrableOn
      (lowRect_meas _) ?_
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      (width_trace a.common.flip.meas a.common.flip.alt a.common.flip.opt),
      measurePreserving_snd.quasiMeasurePreserving.ae (width_trace h.meas h.alt h.min),
      measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I))] with p hx hy hn hl
    rw [pen_value,widthSum,hx hl.1,hy hl.2]
    have hu := a.spike_integrand (lt_of_le_of_ne p.1.2.1 hn.symm) hl.1 hl.2
    have hh : ((upperTrace f p.2:ℝ)-q f)+((upperTrace (flipOuter f) p.1:ℝ)-q (flipOuter f))-u f =
        (upperTrace (flipOuter f) p.1:ℝ)+(upperTrace f p.2:ℝ)-1 := by unfold u t;ring
    rw [hh]
    refine hu.trans_eq ?_
    unfold G
    rw [hx hl.1]
    by_cases hz : p.2 ∈ spikes f
    · rw [indicator_of_mem hz,indicator_of_mem hz,Pi.one_apply,mul_one];rfl
    rw [indicator_of_notMem hz,indicator_of_notMem hz,mul_zero]
  rw [pen_rect h.meas h.alt] at he
  refine he.trans_eq ?_
  unfold G
  rw [lowRect,Measure.volume_eq_prod,← Measure.prod_restrict,integral_prod_mul,
    integral_indicator_one hm,measureReal_def,Measure.restrict_apply hm,
    inter_eq_self_of_subset_left (show spikes f ⊆ Iio (lowerCut f) from fun _ h => h.1),
    mul_comm]
  rfl

theorem spike_total :
    j f + H f ≤ (t f+bCut f)*(q f-bCut f)*u f -
      (t f+bCut f)*area f - (q f-bCut f-spikeLength f)*area (flipOuter f) := by
  have h := a.active.sel.area_identity
  unfold scale at h
  linarith only [h,a.spike_penalty,a.top_charge]

theorem reverse_area : area (flipOuter f) ≤ t f*vm f := by
  rw [area]
  have hw := width_int a.common.flip.meas a.common.flip.alt
  have h : (∫ x in Iio (lowerCut (flipOuter f)), width (flipOuter f) x) ≤
      ∫ _ in Iio (lowerCut (flipOuter f)), vm f := by
    refine setIntegral_mono_on_ae hw.integrableOn (integrable_const _) measurableSet_Iio ?_
    filter_upwards [width_trace a.common.flip.meas a.common.flip.alt a.common.flip.opt] with x hx hl
    rw [hx hl]
    exact V_upper _ hl
  rw [setIntegral_const,smul_eq_mul,massIio] at h
  exact h

#print axioms crossing_tail
#print axioms spike_total
end Colouring.Continuum.Endpoint
