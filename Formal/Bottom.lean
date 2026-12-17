module

public import Positive

@[expose] public section


open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def lowSet (f : Rule) (b : ℝ) : Set (I × I) := {p | (threshold f p : ℝ) ≤ b}

lemma lowSet_meas {f : Rule} (hf : Measurable f) (b : ℝ) : MeasurableSet (lowSet f b) :=
  measurableSet_le (threshold_meas hf).subtype_val measurable_const

lemma missing_le {f : Rule} (hf : Measurable f) (ha : Alternating f) {t b : I} (ht : t ≤ b) :
    (1-(t:ℝ))^2-Sharp.square t (fun x y => bits f (x,t,y)) ≤ volume.real (lowSet f b) := by
  let S : Set (I × I) := Ioi t ×ˢ Ioi t
  let A : Set (I × I) := {p | f (p.1,t,p.2) = true}
  have hm : MeasurableSet A := (event_meas hf).preimage
    (show Measurable fun p : I × I => (p.1,t,p.2) by fun_prop)
  have he : Sharp.square t (fun x y => bits f (x,t,y)) = volume.real (S ∩ A) := by
    have h : volume.restrict S = (volume.restrict (Ioi t)).prod (volume.restrict (Ioi t)) :=
      (Measure.prod_restrict _ _).symm
    erw [inter_comm, measureReal_def, ← Measure.restrict_apply hm, ← measureReal_def,
      ← integral_indicator_one hm,h,integral_prod _ ((integrable_const 1).indicator hm)]
    rfl
  have hv : volume.real S = (1-(t:ℝ))^2 := by
    rw [show S = Ioi t ×ˢ Ioi t from rfl, Measure.volume_eq_prod,measureReal_prod_prod,
      measureReal_def,unitInterval.volume_Ioi, ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2),sq]
  have hsub : S \ A ⊆ lowSet f b := by
    intro p hp
    have h' : {x | f (p.1,x,p.2) = true} ⊆ Iic t := by
      intro x hx
      exact le_of_not_gt fun h => hp.2 (Bool.le_iff_imp.mp (ha le_rfl h.le le_rfl) hx)
    have h := measureReal_mono (μ := volume) h'
    rw [measureReal_def volume (Iic t),unitInterval.volume_Iic,ENNReal.toReal_ofReal t.2.1] at h
    exact h.trans ht
  rw [he,← hv,← measureReal_inter_add_sdiff hm, add_sub_cancel_left]
  exact measureReal_mono hsub

/-- S05 with four times the earlier lower estimate. All hypotheses refer to
the same optimizer at the largest price where the sharp quartic touches. -/
theorem bottom_hole {f : Rule} (hf : Measurable f) (ha : Alternating f)
    {τ : ℝ} (ht : 0 < τ) (hu : τ < 1)
    (hm : ∀ x : ℝ, 0 < x → (gainMax x = 8*gamma*x^4 ↔ x ≤ τ))
    (hc : Sharp.Contact gamma τ (M (event f)) (J (event f))) :
    4*(1-τ)^3 ≤ τ * volume.real {p | threshold f p = 0} := by
  obtain ⟨v,_,hv,hv'⟩ := exists_seq_strictAnti_tendsto' (sub_pos.mpr hu)
  have he (n : ℕ) : 4*(1-v n-τ)^3 ≤ τ*volume.real (lowSet f (v n)) := by
    let b : I := ⟨v n,(hv n).1.le,by linarith [(hv n).2]⟩
    have hb' : b < 1 := show v n < 1 from by linarith [(hv n).2]
    obtain ⟨i,_,hi,h⟩ := positive_near_zero hf ht hm hc (show (0:I) < b from (hv n).1) hb'
    have h' : (i:ℝ) ≤ v n := hi
    have hx : τ < 1-(i:ℝ) := by linarith [(hv n).2]
    have hp := Sharp.profitable (bits_meas hf) (bits_bounds f) (bits_alt ha)
      (hi.trans_lt hb') ht hx h
    exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (show 0 ≤ 1-v n-τ by linarith [(hv n).2]) (by linarith : 1-v n-τ ≤ 1-(i:ℝ)-τ) 3)
      (by norm_num)) (hp.le.trans (mul_le_mul_of_nonneg_left (missing_le hf ha hi) ht.le))
  have hl : Tendsto (fun n => volume (lowSet f (v n))) atTop
      (𝓝 (volume {p | threshold f p = 0})) := by
    refine tendsto_measure_of_tendsto_indicator _ (fun n => lowSet_meas hf _)
      MeasurableSet.univ (measure_ne_top _ _) (Eventually.of_forall fun _ => subset_univ _) ?_
    intro p
    by_cases h : threshold f p = 0
    · exact Eventually.of_forall fun n => iff_of_true
        (show (threshold f p:ℝ) ≤ v n by rw [h]; exact (hv n).1.le) h
    · have h' : (0:ℝ) < threshold f p := lt_of_le_of_ne (threshold f p).2.1
        (fun e => h (Subtype.ext e.symm))
      filter_upwards [hv'.eventually (gt_mem_nhds h')] with n hn
      exact iff_of_false (not_le.mpr hn) h
  have hl' := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hl
  have hh := le_of_tendsto_of_tendsto'
    ((((hv'.const_sub 1).sub_const τ).pow 3).const_mul 4) (hl'.const_mul τ) he
  rw [sub_zero] at hh
  exact hh

theorem first_contact_hole :
    ∃ (τ : ℝ) (f : Rule), 8/9 ≤ τ ∧ τ < 0.91501 ∧ Measurable f ∧ Alternating f ∧
      Sharp.Contact gamma τ (M (event f)) (J (event f)) ∧
      4*(1-τ)^3 ≤ τ * volume.real {p | threshold f p = 0} := by
  obtain ⟨τ,hl,hu,hm,f,hf,ha,hc⟩ := first_contact
  exact ⟨τ,f,hl,hu,hf,ha,hc,bottom_hole hf ha (by linarith) (by linarith) hm hc⟩

end Colouring.Continuum
#print axioms Colouring.Continuum.first_contact_hole
