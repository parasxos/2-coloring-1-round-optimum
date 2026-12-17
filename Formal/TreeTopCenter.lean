module

public import TreeTopOuter

@[expose] public section


/-!
C06. Regular centers approaching one determine the payoff of the
limiting central action, even when the degree sum equals the price.
-/

open MeasureTheory Set Filter
open scoped unitInterval Topology

noncomputable section
namespace Colouring.Continuum.Action

variable {f : Rule} {τ : ℝ}

lemma sample_high {P : I → Prop} (hp : ∀ᵐ b : I, P b) :
    ∃ t : ℕ → I, (∀ n, t n < 1) ∧ Tendsto t atTop (𝓝 1) ∧ ∀ n, P (t n) := by
  obtain ⟨v,hv,he,h⟩ := sample_centers (P := fun x => P (σ x))
    (unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae hp)
  refine ⟨fun n => σ (v n),fun n => ?_,?_,h⟩
  · simpa using unitInterval.symm_lt_symm.mpr (hv n)
  · simpa [Function.comp_def] using (unitInterval.continuous_symm.tendsto 0).comp he

lemma high_degree (hf : Measurable f) (ha : Alternating f)
    {t : ℕ → I} (hp : ∀ n, t n < 1) (ht : Tendsto t atTop (𝓝 1)) (x : I) :
    Tendsto (fun n => (inDeg f (x,t n):ℝ)) atTop (𝓝 (col (hiR f) x)) := by
  let A := fun n => {z | f (z,x,t n) = true}
  let B := {z | (z,x) ∈ hiR f}
  have hm (n) : MeasurableSet (A n) :=
    (event_meas hf).preimage (show Measurable (fun z => (z,x,t n)) by fun_prop)
  have he : Tendsto (fun n => volume (A n)) atTop (𝓝 (volume B)) := by
    refine tendsto_measure_of_tendsto_indicator _ hm MeasurableSet.univ
      (measure_ne_top _ _) (Eventually.of_forall fun _ => subset_univ _) ?_
    intro z
    by_cases h : z ∈ B
    · have h' := (lastR ha z x).mpr h
      simp only [Tree.top,Tree.someOn,decide_eq_true_eq,mem_Iio] at h'
      obtain ⟨y,hy,hy'⟩ := h'
      filter_upwards [ht.eventually (lt_mem_nhds hy)] with n hn
      exact iff_of_true (show z ∈ A n from Bool.le_iff_imp.mp (ha le_rfl le_rfl hn.le) hy') h
    · exact Eventually.of_forall fun n => iff_of_false
        (fun e => h (out_positive_of_bit ha (hp n) e)) h
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp he

lemma high_payoff_at (hf : Measurable f) (ha : Alternating f) {x y : I}
    (hr : ∀ᵐ b : I, f (x,b,y) = true ↔ incident f (x,b,y) < τ) :
    one (hiC f) (x,y) * (τ - row (hiL f) y - col (hiR f) x) =
      max (τ - row (hiL f) y - col (hiR f) x) 0 := by
  obtain ⟨t,hp,ht,hr'⟩ := sample_high hr
  have he : Tendsto (fun n => incident f (x,t n,y)) atTop
      (𝓝 (col (hiR f) x + row (hiL f) y)) :=
    (high_degree hf ha hp ht x).add (high_degree (flipOuter_meas hf) (flipOuter_alt ha) hp ht y)
  by_cases h : (x,y) ∈ hiC f
  · have hh := (lastC ha x y).mpr h
    simp only [Tree.top,Tree.allOn,decide_eq_true_eq,mem_Iio] at hh
    have hu := le_of_tendsto he (Eventually.of_forall fun n => ((hr' n).mp (hh _ (hp n))).le)
    rw [one,indicator_of_mem h,Pi.one_apply,one_mul,max_eq_left (by linarith)]
  · have hh := mt (lastC ha x y).mp h
    simp only [Tree.top,Tree.allOn,decide_eq_true_eq,mem_Iio] at hh
    push Not at hh
    obtain ⟨i,hi,hi'⟩ := hh
    have hl : τ ≤ col (hiR f) x + row (hiL f) y := by
      apply ge_of_tendsto he
      filter_upwards [ht.eventually (lt_mem_nhds hi)] with n hn
      exact le_of_not_gt fun h' => hi' (Bool.le_iff_imp.mp
        (ha le_rfl hn.le le_rfl) ((hr' n).mpr h'))
    rw [one,indicator_of_notMem h,zero_mul,max_eq_right (by linarith)]

lemma col_eq (hf : Measurable f) (ha : Alternating f) :
    ∀ᵐ x, col (hiR f) x = 1-inverseTrace f x := by
  filter_upwards [inverseD_ae ha] with x hx
  have hm : MeasurableSet {z | (outDeg f (z,x):ℝ) = 0} :=
    measurableSet_eq_fun ((outDeg_meas hf).subtype_val.comp (measurable_id.prodMk measurable_const))
      measurable_const
  change volume.real {z | (outDeg f (z,x):ℝ) = 0}ᶜ = _
  rw [measureReal_compl hm,probReal_univ,← hx]
  rfl

lemma high_payoff (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    ∀ᵐ p : Pair,
    one (hiC f) p * (τ - row (hiL f) p.2 - col (hiR f) p.1) =
      max (inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 - 1 - (1-τ)) 0 := by
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.2,p.1.2)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
  have hp := mp.quasiMeasurePreserving.ae hr
  rw [Measure.volume_eq_prod] at hp
  have hx : MeasurePreserving (Prod.fst : Pair → I) volume volume := measurePreserving_fst
  have hy : MeasurePreserving (Prod.snd : Pair → I) volume volume := measurePreserving_snd
  filter_upwards [Measure.ae_ae_of_ae_prod hp,hx.quasiMeasurePreserving.ae (col_eq hf ha),
    hy.quasiMeasurePreserving.ae (col_eq (flipOuter_meas hf) (flipOuter_alt ha))] with p h hx hy
  have hh := high_payoff_at hf ha (x := p.1) (y := p.2) h
  have h' : row (hiL f) p.2 = 1 - inverseTrace (flipOuter f) p.2 := hy
  rw [hh,hx,h']
  congr 1
  ring

lemma inner_eq (hf : Measurable f) (ha : Alternating f)
    (hr : ∀ᵐ p : T, f p = true ↔ incident f p < τ) :
    inner τ (hiL f) (hiC f) (hiR f) =
      ∫ x, ∫ y, max (inverseTrace f x + inverseTrace (flipOuter f) y - 1 - (1-τ)) 0 := by
  let C := one (hiC f)
  let A := fun p : Pair => row (hiL f) p.2
  let B := fun p : Pair => col (hiR f) p.1
  have hC := hiC_meas hf
  have hA : Measurable A := (row_meas (hiL_meas hf)).comp measurable_snd
  have hB : Measurable B := (col_meas (hiR_meas hf)).comp measurable_fst
  have aux {F : Pair → ℝ} (hm : Measurable F) (hb : ∀ p, F p ∈ Icc (0:ℝ) 1) :
      Integrable (fun p => C p * F p) volume := by
    refine Integrable.of_bound ((one_meas hC).mul hm).aestronglyMeasurable 1 ?_
    filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs (F p),abs_of_nonneg (hb p).1]
    by_cases h : p ∈ hiC f <;> simp [C,one,h,(hb p).2]
  have hi := aux hA (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  have hj := aux hB (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
  let H := fun p => τ*C p-C p*A p-C p*B p
  let K := fun p : Pair => max (inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 - 1 - (1-τ)) 0
  have he : H =ᵐ[volume] K := by
    filter_upwards [high_payoff hf ha hr] with p hp
    change τ*C p-C p*A p-C p*B p = _
    change C p * (τ-A p-B p) = K p at hp
    rw [← hp]
    ring
  have hc : Integrable (fun p => τ*C p) volume := (one_int hC).const_mul τ
  have hk : Integrable K volume := (show Integrable H volume from ((hc.sub hi).sub hj)).congr he
  have eq : inner τ (hiL f) (hiC f) (hiR f) = ∫ p, H p := by
    unfold H inner
    erw [integral_sub (hc.sub hi) hj,integral_sub hc hi,integral_const_mul]
  rw [eq,integral_congr_ae he,Measure.volume_eq_prod,integral_prod _ hk]

end Colouring.Continuum.Action
#print axioms Colouring.Continuum.Action.inner_eq
