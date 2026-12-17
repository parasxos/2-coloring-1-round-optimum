module

public import SharpExterior

@[expose] public section


/-! C05. The all-incoming ordered trial bounds the entire positive part
of the limiting price calculation, without choosing a missing-cell boundary. -/

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ}

def IncomingTest (τ : ℝ) (f : Rule) (p : I × I) : Prop :=
  let n := Tree.incoming (event f) p
  let D := Tree.outgoing (event f) p
  τ-(∫ z, Tree.incoming (event f) (z,p.1)) ≤
    τ*(n+D)-n*D-(∫ z, bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1))-
      (∫ w, bits f (p.1,p.2,w)*Tree.outgoing (event f) (p.2,w))

private theorem meas_in (hf : Measurable f) (i : I) :
    Measurable (fun z => Tree.incoming (event f) (z,i)) :=
  (incoming_meas (event_meas hf)).comp (measurable_id.prodMk measurable_const)

private theorem prob_int {g : I → ℝ} (hm : Measurable g)
    (hg : ∀ z, g z ∈ Icc (0:ℝ) 1) : Integrable g volume := by
  refine Integrable.of_bound hm.aestronglyMeasurable 1 ?_
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_of_nonneg (hg z).1]
  exact (hg z).2

private theorem incoming_positive (hf : Measurable f) {i y : I}
    (h : IncomingTest τ f (i,y)) :
    let D := Tree.outgoing (event f) (i,y)
    (1-τ)*D ≤ ∫ z, max (D-τ+Tree.incoming (event f) (z,i)) 0 := by
  let D := Tree.outgoing (event f) (i,y)
  let a := fun z : I => bits f (z,i,y)
  let n := fun z : I => Tree.incoming (event f) (z,i)
  have hm : Measurable a := (bits_meas hf).comp (show Measurable (fun z : I => (z,i,y)) by fun_prop)
  have ha : Integrable a volume := prob_int hm fun _ => bits_bounds _ _
  have hn : Integrable n volume := prob_int (meas_in hf i) fun _ =>
    ⟨measureReal_nonneg,measureReal_le_one⟩
  have han : Integrable (fun z => a z*n z) volume := by
    refine prob_int (hm.mul (meas_in hf i)) fun z => ?_
    have hb : a z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    exact ⟨mul_nonneg hb.1 measureReal_nonneg,
      (mul_le_of_le_one_left measureReal_nonneg hb.2).trans measureReal_le_one⟩
  have hpos : Integrable (fun z => max (D-τ+n z) 0) volume :=
    ((integrable_const _).add hn).sup (integrable_const _)
  have he : (∫ z, a z) = Tree.incoming (event f) (i,y) := by
    have hh : MeasurableSet {z : I | (z,i,y) ∈ event f} :=
      (event_meas hf).preimage (show Measurable (fun z : I => (z,i,y)) by fun_prop)
    exact integral_indicator_one hh
  have hp : 0 ≤ ∫ w, bits f (i,y,w)*Tree.outgoing (event f) (y,w) :=
    integral_nonneg fun _ => mul_nonneg (bits_bounds f _).1 measureReal_nonneg
  have hw := integral_mono ((((integrable_const (D-τ)).add hn).sub
      (ha.const_mul (D-τ))).sub han) hpos (fun z => by
    simp only [Pi.sub_apply,Pi.add_apply]
    have hb : a z ∈ Icc (0:ℝ) 1 := bits_bounds _ _
    rcases le_total 0 (D-τ+n z) with hz|hz
    · rw [max_eq_left hz]
      linarith only [mul_nonneg hb.1 hz]
    · rw [max_eq_right hz]
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb.2) hz])
  simp only [Pi.sub_apply,Pi.add_apply] at hw
  erw [integral_sub
    (((integrable_const (D-τ)).add hn).sub (ha.const_mul (D-τ))) han,
    integral_sub ((integrable_const (D-τ)).add hn) (ha.const_mul (D-τ)),
    integral_add (integrable_const (D-τ)) hn,integral_const_mul,integral_const,
    probReal_univ,one_smul,he] at hw
  unfold IncomingTest at h
  dsimp only [D,a,n] at hw h ⊢
  linarith only [h,hp,hw]

theorem low_width_integral (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (h : ∀ᵐ p, IncomingTest τ f p) :
    ∀ᵐ y : I, (1-τ)*wL f y ≤ ∫ z, max (wL f y - τ + wR f z) 0 := by
  have hh : ∀ᵐ p : I × I, IncomingTest τ f (p.2,p.1) :=
    (show MeasurePreserving (Prod.swap : I × I → I × I) volume volume from
      Measure.measurePreserving_swap).quasiMeasurePreserving.tendsto_ae.eventually h
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh,volume.ae_ne (0:I)] with y hy hy'
  obtain ⟨t,hp,hl,he⟩ := sample_centers hy
  let D := fun n => Tree.outgoing (event f) (t n,y)
  let N := fun n z => Tree.incoming (event f) (z,t n)
  have hd : Tendsto D atTop (𝓝 (wL f y)) :=
    limit_after hf ha hp hl 0 y (lt_of_le_of_ne (show (0:I) ≤ y from y.2.1) hy'.symm)
  have hn (z : I) (hz : 0 < z) : Tendsto (fun n => N n z) atTop (𝓝 (wR f z)) :=
    limit_after (flipOuter_meas hf) (flipOuter_alt ha) hp hl 0 z hz
  have hdct : Tendsto (fun n => ∫ z, max (D n - τ + N n z) 0)
      atTop (𝓝 (∫ z, max (wL f y - τ + wR f z) 0)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 2)
      (fun n => ((measurable_const.add (meas_in hf (t n))).sup
        measurable_const).aestronglyMeasurable) (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with z
      rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
      have hD : D n ≤ 1 := measureReal_le_one
      have hN : N n z ≤ 1 := measureReal_le_one
      exact max_le (by linarith) (by norm_num)
    · filter_upwards [volume.ae_ne (0:I)] with z hz
      have hz' : 0 < z := lt_of_le_of_ne (show (0:I) ≤ z from z.2.1) hz.symm
      exact ((hd.sub_const τ).add (hn z hz')).max tendsto_const_nhds
  exact le_of_tendsto_of_tendsto' (hd.const_mul (1-τ)) hdct (fun n => incoming_positive hf (he n))

theorem low_width_bound (hf : Measurable f) (ha : Alternating f)
    (ht : 0 < τ) (h : ∀ᵐ p, IncomingTest τ f p)
    (hq : 1-τ < (lowerCut f:ℝ)) (ht' : 1-τ < (lowerCut (flipOuter f):ℝ))
    (hc : volume.real (fullCols f) = 1 - (lowerCut f:ℝ))
    (hc' : volume.real (fullRows f) = 1 - (lowerCut (flipOuter f):ℝ))
    (hh : ∀ᵐ y : I, y < lowerCut f → τ - (1 - (lowerCut (flipOuter f):ℝ)) ≤ wL f y) :
    ∀ᵐ y : I, y < lowerCut f → width f y ≤ 1 - (lowerCut f:ℝ) - (lowerCut (flipOuter f):ℝ) := by
  let t := lowerCut (flipOuter f)
  filter_upwards [low_width_integral hf ha ht h,hh] with y hy hy'
  intro hyl
  have hl : τ - (1 - (t:ℝ)) ≤ wL f y := hy' hyl
  have hs : wL f y ≤ τ := (wL_upper hf ha y hc).trans (by linarith)
  have hh' : Integrable (fun z => max (wL f y - τ + wR f z) 0) volume :=
    ((integrable_const _).add (wR_int hf ha)).sup (integrable_const _)
  have hb : (∫ z, max (wL f y - τ + wR f z) 0) ≤
      ∫ z, (Iic t).indicator (fun _ => wL f y - τ + (1 - (t:ℝ))) z := by
    refine integral_mono hh' ((integrable_const _).indicator measurableSet_Iic) ?_
    intro z
    dsimp only
    by_cases hz : z ≤ t
    · rw [indicator_of_mem (show z ∈ Iic t from hz)]
      exact max_le (add_le_add_right
        (wL_upper (flipOuter_meas hf) (flipOuter_alt ha) z hc') _) (by linarith)
    · rw [indicator_of_notMem (show z ∉ Iic t from hz),wR_eq,
        wL_above (flipOuter_alt ha) (lt_of_not_ge hz),add_zero]
      exact max_le (sub_nonpos.mpr hs) le_rfl
  rw [integral_indicator measurableSet_Iic,setIntegral_const,smul_eq_mul,measureReal_def,
    unitInterval.volume_Iic,ENNReal.toReal_ofReal t.2.1] at hb
  have he : (t:ℝ) ≤ wL f y := by
    refine le_of_mul_le_mul_left ?_ (sub_pos.mpr (show 1-τ < (t:ℝ) from ht'))
    linarith only [hy,hb]
  unfold width
  exact sub_le_sub_left he _

#print axioms low_width_bound
end Colouring.Continuum
