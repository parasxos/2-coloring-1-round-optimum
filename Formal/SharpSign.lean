module

public import SharpInversion

@[expose] public section


/-!
C04. The bottom sign is strict, including on the equality set.
One-sided monotonicity of each degree, followed by dominated convergence,
puts the full limiting sum below every incident sum at positive centers.
-/

open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule} {τ : ℝ}

theorem sample_centers {P : I → Prop} (hp : ∀ᵐ b : I, P b) :
    ∃ t : ℕ → I, (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧ ∀ n, P (t n) := by
  obtain ⟨v,_,hv,hv'⟩ := exists_seq_strictAnti_tendsto' (show (0:I) < 1 from zero_lt_one)
  have he (n : ℕ) : ∃ b : I, b ∈ Ioc (0:I) (v n) ∧ P b := by
    have hm : volume (Ioc (0:I) (v n)) ≠ 0 := by
      rw [unitInterval.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (hv n).1)).ne'
    exact Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae hp)
  choose t ht ht' using he
  exact ⟨t,fun n => (ht n).1,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv'
      (fun n => (ht n).1.le) (fun n => (ht n).2),ht'⟩

theorem limit_after (hf : Measurable f) (ha : Alternating f)
    {t : ℕ → I} (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    (x y : I) (hy : 0 < y) :
    Tendsto (fun n => (mass (after f (x,t n,y)):ℝ)) atTop (𝓝 (∫ z, L f y z)) := by
  have he (n) : (mass (after f (x,t n,y)):ℝ) = ∫ z : I, bits f (t n,y,z) := by
    have hm : MeasurableSet {z : I | f (t n,y,z) = true} :=
      (event_meas hf).preimage (show Measurable fun z : I => (t n,y,z) by fun_prop)
    change volume.real {z : I | f (t n,y,z) = true} = _
    rw [← integral_indicator_one hm]
    rfl
  simp_rw [he]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun n => ((bits_meas hf).comp
      (show Measurable fun z : I => (t n,y,z) by fun_prop)).aestronglyMeasurable)
    (integrable_const _) ?_ ?_
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (bits_bounds f _).1]
    exact (bits_bounds f _).2
  · exact Eventually.of_forall fun z => left_lim ha hp ht y z hy

theorem limit_incident (hf : Measurable f) (ha : Alternating f)
    {t : ℕ → I} (hp : ∀ n, 0 < t n) (ht : Tendsto t atTop (𝓝 0))
    {x y : I} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun n => incident f (x,t n,y)) atTop (𝓝 ((∫ z, L f y z) + ∫ z, R f x z)) := by
  rw [add_comm]
  exact (limit_after (flipOuter_meas hf) (flipOuter_alt ha) hp ht y x hx).add
    (limit_after hf ha hp ht x y hy)

theorem low_sign_at (hf : Measurable f) (ha : Alternating f)
    {x y : I} (hx : 0 < x) (hy : 0 < y)
    (hr : ∀ᵐ b : I, f (x,b,y) = true ↔ incident f (x,b,y) < τ) :
    0 < threshold f (x,y) ↔ (∫ z, L f y z) + (∫ z, R f x z) < τ := by
  obtain ⟨t,hp,ht,hr'⟩ := sample_centers hr
  have hl := limit_incident hf ha hp ht hx hy
  constructor
  · intro h
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds h)).exists
    have he := (hr' n).mp (bit_of_lt ha hn)
    refine lt_of_le_of_lt (le_of_tendsto hl ?_) he
    filter_upwards [ht.eventually (gt_mem_nhds (hp n))] with k hk
    unfold incident
    exact add_le_add (show mass (prior f (x,t k,y)) ≤ mass (prior f (x,t n,y)) from
      mass_mono (fun _ => ha le_rfl le_rfl hk.le))
      (show mass (after f (x,t k,y)) ≤ mass (after f (x,t n,y)) from
        mass_mono (fun _ => ha hk.le le_rfl le_rfl))
  · intro h
    obtain ⟨n,hn⟩ := (hl.eventually (gt_mem_nhds h)).exists
    exact threshold_pos ha (hp n) ((hr' n).mpr hn)

theorem low_sign (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ p : I × I, 0 < threshold f p ↔ (∫ y, L f p.2 y) + (∫ x, R f p.1 x) < τ := by
  have mp : MeasurePreserving (fun p : (I × I) × I => (p.1.1,p.2,p.1.2)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
  have hh : ∀ᵐ p : (I × I) × I, f (p.1.1,p.2,p.1.2) = true ↔
      incident f (p.1.1,p.2,p.1.2) < τ := mp.quasiMeasurePreserving.tendsto_ae.eventually hr
  rw [Measure.volume_eq_prod] at hh
  have hp := Measure.ae_ne volume (0:I)
  have a : MeasurePreserving (Prod.fst : I × I → I) volume volume := measurePreserving_fst
  have b : MeasurePreserving (Prod.snd : I × I → I) volume volume := measurePreserving_snd
  filter_upwards [Measure.ae_ae_of_ae_prod hh,a.quasiMeasurePreserving.tendsto_ae.eventually hp,
    b.quasiMeasurePreserving.tendsto_ae.eventually hp] with p h hx hy
  exact low_sign_at hf ha (lt_of_le_of_ne p.1.2.1 (Ne.symm hx))
    (lt_of_le_of_ne p.2.2.1 (Ne.symm hy)) h

theorem flipOuter_strict (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ)) :
    ∀ᵐ p : T, incident (flipOuter f) p ≠ τ ∧
      (flipOuter f p = true ↔ incident (flipOuter f) p < τ) :=
  (flipOuter_notie (hr.mono fun _ h => h.1)).and (flipOuter_response (hr.mono fun _ h => h.2))

theorem low_cap (hf : Measurable f) (ha : Alternating f) (ht : 0 < τ) (hu : τ < 1)
    (hr : ∀ᵐ p : T, incident f p ≠ τ ∧ (f p = true ↔ incident f p < τ))
    (hb : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut f → threshold f (a,b) = 0)
    (hb' : ∀ a b : I, (a:ℝ) < 1-τ → b < lowerCut (flipOuter f) →
      threshold (flipOuter f) (a,b) = 0)
    (ht' : 1-τ < (lowerCut (flipOuter f):ℝ)) :
    ∀ᵐ i : I, i < lowerCut f →
      τ - (1 - (lowerCut (flipOuter f):ℝ)) ≤ ∫ y, L f i y := by
  have inv := bottom_inversion (flipOuter_alt ha) ht hu hb' (flipOuter_strict hr)
  have hs : ∀ᵐ p : I × I, 0 < threshold f (p.2,p.1) ↔
      (∫ y, L f p.1 y) + (∫ x, R f p.2 x) < τ :=
    (show MeasurePreserving (Prod.swap : I × I → I × I) volume volume from
      Measure.measurePreserving_swap).quasiMeasurePreserving.tendsto_ae.eventually
      (low_sign hf ha (hr.mono fun _ h => h.2))
  rw [Measure.volume_eq_prod] at hs
  filter_upwards [Measure.ae_ae_of_ae_prod hs] with i hi
  intro hi'
  let d : I := ⟨1-τ,by linarith,by linarith⟩
  have hm : volume (Iio d) ≠ 0 := by
    rw [unitInterval.volume_Iio]
    exact (ENNReal.ofReal_pos.mpr (show (0:ℝ) < d from sub_pos.mpr hu)).ne'
  obtain ⟨x,hx,hx',he,hn⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm
    (ae_restrict_of_ae (hi.and (inv.and (Measure.ae_ne volume (0:I)))))
  have hp : (0:I) < x := lt_of_le_of_ne x.2.1 hn.symm
  have h1 := he (lt_trans (show x < d from hx) (show d < lowerCut (flipOuter f) from ht'))
  change 1 - (upperTrace (flipOuter f) x:ℝ) = ∫ z, R f x z at h1
  have h2 : (lowerCut (flipOuter f):ℝ) ≤ upperTrace (flipOuter f) x :=
    lowerCut_le_upperTrace _ hp
  have h3 := le_of_not_gt (mt hx'.mpr (not_lt.mpr (hb x i hx hi').le))
  linarith only [h1,h2,h3]

#print axioms low_sign
#print axioms low_cap
end Colouring.Continuum
