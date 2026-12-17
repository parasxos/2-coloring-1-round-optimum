module

public import Zero

@[expose] public section


open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

variable {f : Rule}

namespace BasePair

lemma out_int (hf : Measurable f) (i : I) :
    Integrable (fun z => Tree.outgoing (event f) (i,z)) volume :=
  PairStep.price_int ((outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id))
    (fun z => (outDeg f (i,z)).2)

lemma incoming_bits (hf : Measurable f) (p : I × I) :
    (∫ x, bits f (x,p.1,p.2)) = Tree.incoming (event f) p := by
  have hs : MeasurableSet {x : I | (x,p) ∈ event f} :=
    (event_meas hf).preimage (measurable_id.prodMk measurable_const)
  exact integral_indicator_one hs

lemma out_bits (hf : Measurable f) (p : I × I) :
    (∫ x, bits f (p.1,p.2,x)) = Tree.outgoing (event f) p :=
  incoming_bits (flipOuter_meas hf) (p.2,p.1)

lemma out_limit (hf : Measurable f) (ha : Alternating f) {v : ℕ → I} (hp : ∀ n, 0 < v n)
    (ht : Tendsto v atTop (𝓝 0)) {U : Set I} (_hu : MeasurableSet U) :
    Tendsto (fun n => ∫ z in U, Tree.outgoing (event f) (v n,z)) atTop (𝓝 (∫ z in U, wL f z)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
  · intro n
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ Tree.outgoing (event f) (v n,z) from measureReal_nonneg)]
    exact measureReal_le_one
  · apply ae_restrict_of_ae
    filter_upwards [volume.ae_ne (0:I)] with z hz
    simp_rw [← out_bits hf]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1) _ (integrable_const _)
    · intro n
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_of_nonneg (bits_bounds f _).1]
      exact (bits_bounds _ _).2
    · exact Eventually.of_forall fun y => left_lim ha hp ht z y
        (lt_of_le_of_ne z.2.1 (Ne.symm hz))
    · exact fun n => ((bits_meas hf).comp
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
  · exact fun n => (out_int hf (v n)).aestronglyMeasurable.restrict

lemma out_le {i : I} (hi : 0 < i) (hf : Measurable f) (ha : Alternating f) (z : I) :
    wL f z ≤ Tree.outgoing (event f) (i,z) := by
  have hm : MeasurableSet {y | (z,y) ∈ leftLow f} :=
    (leftLow_meas hf ha).preimage (measurable_const.prodMk measurable_id)
  change (∫ y, ({y | (z,y) ∈ leftLow f} : Set I).indicator (1 : I → ℝ) y) ≤ _
  rw [integral_indicator_one hm]
  exact measureReal_mono (μ := volume)
    (show {y | (z,y) ∈ leftLow f} ⊆ {y | (i,z,y) ∈ event f} from fun _ hy => hy.2 i hi)

lemma pair_small (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {r : I} (hr : 0 < r) {P : I × I → Prop} (hp : ∀ᵐ p, P p) :
    ∃ p : I × I, 0 < p.1 ∧ p.1 < r ∧ 0 < p.2 ∧ p.2 < r ∧
      Tree.outgoing (event f) p ≤ 1 - (lowerCut f:ℝ) + r ∧ P p := by
  rw [Measure.volume_eq_prod] at hp
  have e := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)
  obtain ⟨y,hy,hP⟩ := low_hit hr e
  by_cases hq : lowerCut f ≤ r
  · obtain ⟨x,hx,h⟩ := low_hit hr hP
    have he : (lowerCut f:ℝ) ≤ r := hq
    exact ⟨(x,y),hx.1,hx.2,hy.1,hy.2,le_trans (outDeg f (x,y)).2.2 (by linarith),h⟩
  let c : I := ⟨(lowerCut f:ℝ)-r,sub_nonneg.mpr (lt_of_not_ge hq).le,
    (sub_le_self _ r.2.1).trans (lowerCut f).2.2⟩
  have hc : c < lowerCut f := show (lowerCut f:ℝ)-r < _ from sub_lt_self _ hr
  have hl : lowerTrace f c < y := (trace_below_cut hf ha h hc).trans_lt hy.1
  obtain ⟨a,ha'⟩ := iInf_lt_iff.mp hl
  obtain ⟨ha0,he⟩ := iInf_lt_iff.mp ha'
  obtain ⟨x,hx,h⟩ := low_hit (lt_min hr ha0) hP
  refine ⟨(x,y),hx.1,(lt_min_iff.mp hx.2).1,hy.1,hy.2,?_,h⟩
  have sub : {z | (x,y,z) ∈ event f} ⊆ Ioi c := by
    intro z hz
    by_contra! h'
    have hm : threshold f (x,z) ≤ threshold f (a,c) :=
      threshold_mono ha (show (x,z) ≤ (a,c) from ⟨(lt_min_iff.mp hx.2).2.le,le_of_not_gt h'⟩)
    exact he.not_ge ((threshold_of_bit ha hz).trans hm)
  have hl := measureReal_mono (μ := volume) sub
  rw [measureReal_def volume (Ioi c),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr c.2.2)] at hl
  exact hl.trans_eq (by change 1-((lowerCut f:ℝ)-r) = _; ring)
end BasePair
end Colouring.Continuum
#print axioms Colouring.Continuum.BasePair.pair_small
