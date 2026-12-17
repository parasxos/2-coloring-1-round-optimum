module

public import TreeWeightedHinge

@[expose] public section


/-! W06 and W15. The sign of the central action follows by taking
typical centers to the endpoint. No response at the endpoint itself
is required. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.OneAtTies
open Colouring.Continuum.Action

variable {f : Rule} {τ : ℝ}

lemma at_limit (hf : Measurable f) (ha : Alternating f) {x y : I}
    (hr : ∀ᵐ b : I, f (x,b,y) = true ↔ incident f (x,b,y) ≤ τ) :
    (threshold f (x,y) = 1 → row (hiL f) y + col (hiR f) x ≤ τ) ∧
    (threshold f (x,y) ≠ 1 → τ ≤ row (hiL f) y + col (hiR f) x) := by
  obtain ⟨t,hp,ht,hr'⟩ := sample_high hr
  have he : Tendsto (fun n => incident f (x,t n,y)) atTop
      (𝓝 (col (hiR f) x + row (hiL f) y)) :=
    (high_degree hf ha hp ht x).add (high_degree (flipOuter_meas hf) (flipOuter_alt ha) hp ht y)
  rw [add_comm]
  constructor
  · intro h
    exact le_of_tendsto he (Eventually.of_forall fun n =>
      (hr' n).mp (bit_of_lt ha ((hp n).trans_eq h.symm)))
  intro h
  have hu : threshold f (x,y) < 1 := lt_of_le_of_ne (threshold f (x,y)).2.2 h
  apply ge_of_tendsto he
  filter_upwards [ht.eventually (lt_mem_nhds hu)] with n hn
  exact le_of_not_gt fun h' => hn.not_ge (threshold_of_bit ha ((hr' n).mpr h'.le))

theorem central_sign (hf : Measurable f) (ha : Alternating f) (hr : OneAtTies τ f) :
    ∀ᵐ p : Pair,
      (threshold f p = 1 → 1+(1-τ) ≤ inverseTrace f p.1 + inverseTrace (flipOuter f) p.2) ∧
      (threshold f p ≠ 1 → inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 ≤ 1+(1-τ)) := by
  have mp : MeasurePreserving (fun p : Pair × I => (p.1.1,p.2,p.1.2)) volume volume :=
    ((MeasurePreserving.id volume).prod Measure.measurePreserving_swap).comp volume_preserving_prodAssoc
  have hp := mp.quasiMeasurePreserving.ae (show ∀ᵐ p : T, f p = true ↔ incident f p ≤ τ from hr)
  rw [Measure.volume_eq_prod] at hp
  have hx : MeasurePreserving (Prod.fst : Pair → I) volume volume := measurePreserving_fst
  have hy : MeasurePreserving (Prod.snd : Pair → I) volume volume := measurePreserving_snd
  filter_upwards [Measure.ae_ae_of_ae_prod hp,hx.quasiMeasurePreserving.ae (col_eq hf ha),
    hy.quasiMeasurePreserving.ae (col_eq (flipOuter_meas hf) (flipOuter_alt ha))] with p h hx hy
  have hh := at_limit hf ha (x:=p.1) (y:=p.2) h
  have h' : row (hiL f) p.2 = 1 - inverseTrace (flipOuter f) p.2 := hy
  rw [hx,h'] at hh
  exact ⟨fun h => by linarith only [hh.1 h],fun h => by linarith only [hh.2 h]⟩

lemma high_payoff (hf : Measurable f) (ha : Alternating f) (hr : OneAtTies τ f) :
    ∀ᵐ p : Pair,
    one (hiC f) p * (τ - row (hiL f) p.2 - col (hiR f) p.1) =
      max (inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 - 1 - (1-τ)) 0 := by
  filter_upwards [central_sign hf ha hr, measurePreserving_fst.quasiMeasurePreserving.ae (col_eq hf ha),
    measurePreserving_snd.quasiMeasurePreserving.ae (col_eq (flipOuter_meas hf) (flipOuter_alt ha))]
    with p h hx hy
  have h' : row (hiL f) p.2 = 1 - inverseTrace (flipOuter f) p.2 := hy
  rw [hx,h',one]
  by_cases hh : p ∈ hiC f
  · rw [indicator_of_mem hh,Pi.one_apply,max_eq_left (by linarith only [h.1 hh])]
    ring
  rw [indicator_of_notMem hh,zero_mul,max_eq_right (by linarith only [h.2 hh])]

lemma inner_eq (hf : Measurable f) (ha : Alternating f)
    (hr : OneAtTies τ f) :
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
    filter_upwards [OneAtTies.high_payoff hf ha hr] with p hp
    change τ*C p-C p*A p-C p*B p = _
    change C p * (τ-A p-B p) = K p at hp
    rw [← hp]
    ring
  have hc : Integrable (fun p => τ*C p) volume := (one_int hC).const_mul τ
  have hk : Integrable K volume := (show Integrable H volume from ((hc.sub hi).sub hj)).congr he
  have eq : inner τ (hiL f) (hiC f) (hiR f) = ∫ p, H p := by
    unfold H Action.inner
    erw [integral_sub (hc.sub hi) hj,integral_sub hc hi,integral_const_mul]
  rw [eq,integral_congr_ae he,Measure.volume_eq_prod,integral_prod _ hk]

#print axioms central_sign
#print axioms OneAtTies.inner_eq
end Colouring.Continuum.OneAtTies
