module

public import SharpMarked
public import TreeForced
public import SharpCap

@[expose] public section


/-!
C05 and C09. For a typical y above the cut, choose a regular i
strictly below the cut with upper trace below y. This makes the
actual lengths at (i,y) exactly one and zero. The ordered test
then bounds the exterior profile without taking limits of prices.
-/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ} {s : I}

def TailTest (τ : ℝ) (f : Rule) (p : I × I) : Prop :=
  let U := Ioi (lowerCut (flipOuter f))
  let V := Ioi (upperTrace f p.2)
  let n := Tree.incoming (event f) p
  let D := Tree.outgoing (event f) p
  τ*(volume.real U+volume.real V)-volume.real U*volume.real V-
    (∫ z in U, Tree.incoming (event f) (z,p.1))-(∫ w in V, Tree.outgoing (event f) (p.2,w)) ≤
    τ*(n+D)-n*D-(∫ z, bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1))-
      (∫ w, bits f (p.1,p.2,w)*Tree.outgoing (event f) (p.2,w))

theorem low_outgoing_le (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ y : I, ∀ i : I, (i:ℝ) < 1-τ →
      Tree.outgoing (event f) (i,y) ≤ 1 - (upperTrace f y:ℝ) := by
  filter_upwards [ae_triple_lines hr] with y hy
  intro i hi
  have hh : {w | (i,y,w) ∈ event f} ≤ᵐ[volume] Ici (upperTrace f y) := by
    filter_upwards [hy] with w hw
    exact fun h => le_of_not_gt fun h' => outer_inactive ha h' hw.1 hi h
  have he := ENNReal.toReal_mono (measure_ne_top volume _) (measure_mono_ae hh)
  rw [unitInterval.volume_Ici,ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f y).2.2)] at he
  exact he

private theorem wR_le (hf : Measurable f) (ha : Alternating f) {i : I} (hi : 0 < i) (z : I) :
    wR f z ≤ Tree.incoming (event f) (z,i) := by
  have h : MeasurableSet {w | (z,w) ∈ rightLow f} :=
    (rightLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
  change (∫ w, ({w | (z,w) ∈ rightLow f} : Set I).indicator (1 : I → ℝ) w) ≤ _
  rw [integral_indicator_one h]
  exact measureReal_mono (μ := volume)
    (show {w | (z,w) ∈ rightLow f} ⊆ {w | (w,z,i) ∈ event f} from fun _ hw => hw.2 i hi)

private theorem charge_bound (hf : Measurable f) (ha : Alternating f) {i : I} (hi : 0 < i) :
    let t := lowerCut (flipOuter f)
    (t:ℝ)*(1-(t:ℝ))-area (flipOuter f) + (∫ z in Ioi t, Tree.incoming (event f) (z,i)) ≤
      ∫ z, Tree.incoming (event f) (z,i) := by
  let t := lowerCut (flipOuter f)
  let n := fun z : I => Tree.incoming (event f) (z,i)
  have hn : Measurable n := (incoming_meas (event_meas hf)).comp (measurable_id.prodMk measurable_const)
  have hi' : Integrable n volume := by
    refine Integrable.of_bound hn.aestronglyMeasurable 1 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, show n z = volume.real {w | (w,z,i) ∈ event f} from rfl,
      abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have h : (∫ z, wR f z) ≤ ∫ z in (Ioi t)ᶜ, n z := by
    rw [← integral_indicator measurableSet_Ioi.compl]
    apply integral_mono (wR_int hf ha) (hi'.indicator measurableSet_Ioi.compl)
    intro z
    by_cases hz : t < z
    · rw [indicator_of_notMem (show z ∉ (Ioi t)ᶜ from fun h' => h' hz),wR_eq,
        wL_above (flipOuter_alt ha) hz]
    · rw [indicator_of_mem (show z ∈ (Ioi t)ᶜ from hz)]
      exact wR_le hf ha hi z
  rw [wR_eq,area_layer (flipOuter_meas hf) (flipOuter_alt ha)] at h
  exact (add_le_add_left h _).trans_eq
    ((add_comm _ _).trans (integral_add_compl measurableSet_Ioi hi'))

private theorem tail_zero (ha : Alternating f) (y : I) :
    (∫ w in Ioi (upperTrace f y), Tree.outgoing (event f) (y,w)) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  exact after_zero_above ha hw 0

private theorem test_upper (hf : Measurable f) (ha : Alternating f)
    {i y : I} (hi : 0 < i) (hy : upperTrace f i < y)
    (ht : 1-τ < (lowerCut (flipOuter f):ℝ))
    (h1 : ∀ᵐ z : I, f (z,i,y) = true) (h : TailTest τ f (i,y)) :
    let t := (lowerCut (flipOuter f):ℝ)
    1 - (upperTrace f y:ℝ) ≤ t + area (flipOuter f)/(t-(1-τ)) := by
  have h2 : Tree.incoming (event f) (i,y) = 1 := by
    have e : {z | (z,i,y) ∈ event f} =ᵐ[volume] univ := by
      filter_upwards [h1] with z hz
      exact iff_of_true hz (mem_univ _)
    exact (measureReal_congr e).trans probReal_univ
  have h3 : Tree.outgoing (event f) (i,y) = 0 := after_zero_above ha hy 0
  have h4 : (∫ z, bits f (z,i,y)*Tree.incoming (event f) (z,i)) =
      ∫ z, Tree.incoming (event f) (z,i) := by
    apply integral_congr_ae
    filter_upwards [h1] with z hz
    rw [bits,indicator_of_mem (show (z,i,y) ∈ event f from hz),Pi.one_apply,one_mul]
  have h5 : 0 ≤ ∫ w, bits f (i,y,w)*Tree.outgoing (event f) (y,w) :=
    integral_nonneg fun _ => mul_nonneg (bits_bounds f _).1 measureReal_nonneg
  have vol (x : I) : volume.real (Ioi x) = 1-(x:ℝ) := by
    rw [measureReal_def,unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr x.2.2)]
  unfold TailTest at h
  dsimp only at h ⊢
  rw [h2,h3,h4,vol,vol,tail_zero ha] at h
  apply (sub_le_iff_le_add'.mp ?_)
  rw [le_div_iff₀ (sub_pos.mpr ht)]
  have he := charge_bound hf ha hi
  dsimp only at he
  linarith only [h,he,h5]

theorem exterior_upper (hf : Measurable f) (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    (hq : 1-τ < (lowerCut f:ℝ)) (ht' : 1-τ < (lowerCut (flipOuter f):ℝ))
    (h : ∀ᵐ p, TailTest τ f p) :
    ∀ᵐ y : I, lowerCut f < y →
      1 - (upperTrace f y:ℝ) ≤ (lowerCut (flipOuter f):ℝ) +
        area (flipOuter f)/((lowerCut (flipOuter f):ℝ)-(1-τ)) := by
  let P := fun p : T => incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ)
  have h1 : ∀ᵐ p : T, P (p.2.2,p.2.1,p.1) :=
    reverse_outer.quasiMeasurePreserving.tendsto_ae.eventually hr
  have h2 : ∀ᵐ p : I × I, TailTest τ f (p.2,p.1) :=
    (show MeasurePreserving (Prod.swap : I × I → I × I) volume volume from
      Measure.measurePreserving_swap).quasiMeasurePreserving.tendsto_ae.eventually h
  rw [Measure.volume_eq_prod] at h1 h2
  filter_upwards [Measure.ae_ae_of_ae_prod h2,Measure.ae_ae_of_ae_prod h1] with y hy hr'
  intro hq'
  rw [Measure.volume_eq_prod] at hr'
  obtain ⟨j,hj⟩ := iInf_lt_iff.mp hq'
  obtain ⟨hj',hj''⟩ := iInf_lt_iff.mp hj
  have qpos : (0:I) < lowerCut f := (sub_pos.mpr hu).trans hq
  obtain ⟨i,hi,he,hz⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := volume) (s := Ioo (0:I) (min j (lowerCut f)))
    (by rw [unitInterval.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr
      (sub_pos.mpr (lt_min hj' qpos))).ne')
    (ae_restrict_of_ae (hy.and (Measure.ae_ae_of_ae_prod hr')))
  have hiq := hi.2.trans_le (min_le_right _ _)
  have hiy := (upperTrace_mono ha (hi.2.le.trans (min_le_left _ _))).trans_lt hj''
  refine test_upper hf ha hi.1 hiy ht' ?_ he
  filter_upwards [hz,Measure.ae_ne volume (0:I)] with z hz' hz''
  apply hz'.2.mpr
  apply lt_of_le_of_ne _ hz'.1
  unfold incident
  rw [after_zero_above ha hiy,add_zero]
  exact prior_le_of_border ha ht hu hb hiq (lt_of_le_of_ne z.2.1 hz''.symm) y

theorem Onset.separated (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    q + area f/(q-(1-τ)) + t + area (flipOuter f)/(t-(1-τ)) < τ := by
  have hc := a.cuts.2.2.2.2.1
  have he := Sharp.exterior_separation (by linarith [a.upper]) (by linarith [a.lower])
    a.balance ((le_div_iff₀ (by linarith [a.lt])).mpr
      (by rw [mul_comm]; exact a.penalty_bounds.2.2.2.2.2))
  rwa [sub_sub_cancel] at he

theorem Onset.high_of_tests (a : Onset τ f) (hs : (s:ℝ) = 1-τ)
    (h : ∀ᵐ p, TailTest τ f p) (h' : ∀ᵐ p, TailTest τ (flipOuter f) p) :
    ∀ᵐ p : T, lowerCut (flipOuter f) < p.1 → p.2.1 < s →
      lowerCut f < p.2.2 → f p = true := by
  obtain ⟨_,_,hq,ht,_,hb,hb'⟩ := a.cuts
  have hr := a.no_ties.and a.response
  have hf' := flipOuter_meas a.meas
  have ha' := flipOuter_alt a.alt
  have hy := exterior_upper a.meas a.alt a.pos a.lt hr hb hq ht h
  have hx := exterior_upper hf' ha' a.pos a.lt (flipOuter_strict hr)
    (fun x y hx hy => hb' y x hy hx) ht hq h'
  have ply := hy.and (low_outgoing_le a.alt a.response)
  have plx := hx.and (low_outgoing_le ha' (flipOuter_response a.response))
  have p1 : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have p3 : MeasurePreserving (fun p : T => p.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [a.response,p1.quasiMeasurePreserving.tendsto_ae.eventually plx,
    p3.quasiMeasurePreserving.tendsto_ae.eventually ply] with p hp h1 h3
  intro hpt hi hpq
  have hd : (p.2.1:ℝ) < 1-τ := (show (p.2.1:ℝ) < s from hi).trans_eq hs
  have hl := (h1.2 _ hd).trans (h1.1 hpt)
  have hu := (h3.2 _ hd).trans (h3.1 hpq)
  apply hp.mpr
  change Tree.outgoing (event (flipOuter f)) (p.2.1,p.1) +
    Tree.outgoing (event f) (p.2.1,p.2.2) < τ
  refine lt_of_le_of_lt (add_le_add hl hu) ?_
  have he := a.separated
  dsimp only at he
  rw [← add_assoc]
  exact he

#print axioms Onset.high_of_tests
end Colouring.Continuum
