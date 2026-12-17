module

public import ZeroPair

@[expose] public section


/-! Z06. One ordered limit suffices for the bound on a whole line.
The other direction follows by outer reversal. -/
open MeasureTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.BasePair

variable {f : Rule}

def charge (q : ℝ) (w : I → ℝ) := ∫ z, max (q - w z) 0

lemma price_bound (hf : Measurable f) (ha : Alternating f)
    {p : I × I} (hi : 0 < p.1) (q : ℝ) :
    q*Tree.incoming (event f) p - (∫ z, bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1)) ≤
      charge q (wR f) := by
  let A := {z : I | (z,p) ∈ event f}
  have hm : MeasurableSet A := (event_meas hf).preimage (measurable_id.prodMk measurable_const)
  let N := fun z => Tree.incoming (event f) (z,p.1)
  have hn : Integrable N volume := out_int (flipOuter_meas hf) p.1
  have he (z : I) : bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1) = A.indicator N z := by
    by_cases hz : (z,p) ∈ event f <;> simp [bits,A,N,indicator,hz]
  have hi₁ : Integrable (fun z => q*bits f (z,p.1,p.2)) volume :=
    ((integrable_const (1:ℝ)).indicator hm).const_mul q
  rw [← incoming_bits hf,← integral_const_mul]
  simp_rw [he]
  rw [← integral_sub hi₁ (hn.indicator hm)]
  have hw : Integrable (wR f) volume := wL_int (flipOuter_meas hf) (flipOuter_alt ha)
  apply integral_mono (hi₁.sub (hn.indicator hm))
    (((integrable_const q).sub hw).sup (integrable_const 0))
  intro z
  have hr : wR f z ≤ N z := out_le hi (flipOuter_meas hf) (flipOuter_alt ha) z
  change q * bits f (z,p.1,p.2) - A.indicator N z ≤ max (q-wR f z) 0
  by_cases hz : (z,p) ∈ event f
  · rw [bits,indicator_of_mem hz,Pi.one_apply,mul_one,indicator_of_mem (show z ∈ A from hz)]
    exact le_max_of_le_left (sub_le_sub_left hr q)
  · simp [bits,A,hz]

lemma mono_cost (hf : Measurable f) (ha : Alternating f)
    {i r : I} (hr : i ≤ r) (S : Set I) :
    (∫ z in S, Tree.outgoing (event f) (i,z)) ≤ ∫ z in S, Tree.outgoing (event f) (r,z) := by
  apply setIntegral_mono (out_int hf i).integrableOn (out_int hf r).integrableOn
  intro z
  exact measureReal_mono (μ := volume)
    (show {y | (i,z,y) ∈ event f} ⊆ {y | (r,z,y) ∈ event f} from
      fun _ hy => Bool.le_iff_imp.mp (ha hr le_rfl le_rfl) hy)

lemma lower_trial (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {U V : Set I} (hu : MeasurableSet U) (hv : MeasurableSet V) {r : I} (hr : 0 < r) :
    volume.real U+volume.real V-volume.real U*volume.real V-
      (∫ z in U, Tree.incoming (event f) (z,r))-(∫ z in V, Tree.outgoing (event f) (r,z)) ≤
    1-(lowerCut f:ℝ) + charge (lowerCut f) (wR f) + r := by
  have ho : Optimal (2-2*(1:ℝ)) f := by norm_num; exact fun g hg => h.1 g hg.nullMeasurable
  have hh := ordered_response hf ho (fun _ => U) (fun _ => V)
    (hu.preimage measurable_snd) (hv.preimage measurable_snd)
  obtain ⟨p,hp,hpr,_,hpr',hd,ht⟩ := pair_small hf ha h hr hh
  have hl := price_bound hf ha hp (lowerCut f)
  have hm : (∫ z in U, Tree.incoming (event f) (z,p.1)) ≤ ∫ z in U, Tree.incoming (event f) (z,r) :=
    mono_cost (flipOuter_meas hf) (flipOuter_alt ha) hpr.le U
  have hn : Tree.incoming (event f) p ≤ 1 := measureReal_le_one
  have he := mul_le_mul_of_nonneg_right hd (sub_nonneg.mpr hn)
  have hg : 0 ≤ ∫ w, bits f (p.1,p.2,w)*Tree.outgoing (event f) (p.2,w) :=
    integral_nonneg fun w => mul_nonneg (bits_bounds f _).1 measureReal_nonneg
  linarith only [ht,hm,mono_cost hf ha hpr'.le V,hl,he,hg,
    mul_nonneg r.2.1 (show 0 ≤ Tree.incoming (event f) p from measureReal_nonneg)]

theorem ordered_bottom (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {U V : Set I} (hu : MeasurableSet U) (hv : MeasurableSet V) :
    volume.real U+volume.real V-volume.real U*volume.real V-
      (∫ z in U, wR f z)-(∫ z in V, wL f z) ≤
    1-(lowerCut f:ℝ) + charge (lowerCut f) (wR f) := by
  obtain ⟨v,_,hp,ht⟩ := exists_seq_strictAnti_tendsto' (show (0:I) < 1 from zero_lt_one)
  have h₁ := out_limit (flipOuter_meas hf) (flipOuter_alt ha) (fun n => (hp n).1) ht hu
  have h₂ := out_limit hf ha (fun n => (hp n).1) ht hv
  have h₃ : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 0) := (continuous_subtype_val.tendsto _).comp ht
  have h₄ := h₃.const_add (1-(lowerCut f:ℝ)+charge (lowerCut f) (wR f))
  rw [add_zero] at h₄
  exact le_of_tendsto_of_tendsto' ((h₁.const_sub
    (volume.real U+volume.real V-volume.real U*volume.real V)).sub h₂) h₄
    (fun n => lower_trial hf ha h hu hv (hp n).1)
end Colouring.Continuum.BasePair
#print axioms Colouring.Continuum.BasePair.ordered_bottom
