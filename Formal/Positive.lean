module

public import Hole
public import Contact

@[expose] public section

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Sharp

lemma profitable {f : I × I × I → ℝ} (hf : Measurable f) (hf' : ∀ p, f p ∈ Icc (0:ℝ) 1)
    (halt : Compressed f) {t : I} (ht : t < 1)
    {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1-(t:ℝ))
    (h : overlapShell f t < τ*(meanShell f t - (1-(t:ℝ))^2)) :
    4*(1-(t:ℝ)-τ)^3 < τ*((1-(t:ℝ))^2-square t (fun x y => f (x,t,y))) := by
  have hs : 0 < 1-(t:ℝ) := sub_pos.mpr (unitInterval.coe_lt_one.mpr ht)
  let μ : Measure I := ProbabilityTheory.cond volume (Ioi t)
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.cond_isProbabilityMeasure (by
      rw [unitInterval.volume_Ioi]
      exact (ENNReal.ofReal_pos.mpr hs).ne')
  let j := fun x : I => max t x
  have hj : Measurable j := by unfold j; fun_prop
  have ht : ∀ x, t ≤ j x := fun x => le_max_left _ _
  have aux :
      4*(1-τ/(1-(t:ℝ)))^3 < τ/(1-(t:ℝ))*(1-∫ x, ∫ y, f (j x,t,j y) ∂μ ∂μ) := by
    refine degree_hole (μ := μ)
      (A := fun x y => f (t,j x,j y)) (B := fun x y => f (j x,t,j y))
      (C := fun x y => f (j y,j x,t))
      (U := fun x => f (j x,t,t)) (V := fun x => f (t,t,j x))
      (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop)
      (by unfold Function.uncurry; fun_prop)
      (by fun_prop) (by fun_prop)
      (fun _ _ => hf' _) (fun _ _ => hf' _) (fun _ _ => hf' _)
      (fun _ => hf' _) (fun _ => hf' _)
      (fun x _ => halt le_rfl (ht x) le_rfl) (fun x _ => halt le_rfl (ht x) le_rfl)
      (fun x _ => halt le_rfl le_rfl (ht x)) (fun x _ => halt (ht x) le_rfl le_rfl) (div_pos hτ hs) ((div_lt_one hs).mpr hτ') ?_
    have he := unscale2 t (fun x y => f (t,x,y))
    have h1 := unscale3 t (fun x y z => f (t,x,y)*f (z,t,x))
    have h2 := unscale3 t (fun x y z => f (y,x,t)*f (x,t,z))
    simp only [integral_const_mul, integral_mul_const] at h1 h2
    unfold μ j
    rw [h1,h2,he,unscale2 t (fun x y => f (y,x,t)),unscale2 t (fun x y => f (x,t,y))]
    field_simp
    unfold meanShell overlapShell at h
    linarith only [h]
  unfold μ j at aux
  rw [unscale2 t (fun x y => f (x,t,y))] at aux
  field_simp at aux
  linarith only [aux]

lemma prefix_given {f : Rule} (hf : Measurable f) (h : ∀ x, f x ∈ Icc (0:ℝ) 1)
    {b : I} {τ : ℝ} (ht : 0 < τ)
    (hx : ∀ t : I, 0 < t → t ≤ b → τ*(meanShell f t - (1-(t:ℝ))^2) ≤ overlapShell f t) :
    (∫ p in (highTriple b)ᶜ, f p) - (1 - (1-(b:ℝ))^3)/3 ≤
      1/τ * ∫ p in (highQuad b)ᶜ, pair f p := by
  obtain ⟨hm,im⟩ := mean_split b hf h
  obtain ⟨hj,ij⟩ := collision_split b hf h
  have hp : 0 ≤ 1/τ := by positivity
  have ix : IntegrableOn (fun t : I => (1-(t:ℝ))^2) (Iic b) volume :=
    (show Continuous (fun t : I => (1-(t:ℝ))^2) by fun_prop).continuousOn.integrableOn_compact
      isClosed_Iic.isCompact
  rw [← reference_mass]
  refine (sub_le_sub hm le_rfl).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj hp)
  rw [← integral_sub im ix, ← integral_const_mul]
  apply integral_mono_ae (im.sub ix) (ij.const_mul (1/τ))
  filter_upwards [ae_restrict_mem measurableSet_Iic, ae_restrict_of_ae (Measure.ae_ne volume (0:I))] with t hb hn

  simp only [Pi.sub_apply,one_div,inv_mul_eq_div,le_div_iff₀ ht]
  simpa only [mul_comm] using hx t (lt_of_le_of_ne t.2.1 hn.symm) hb

end Colouring.Sharp

namespace Colouring.Continuum
open Colouring.Tree

def bits (f : Rule) : Sharp.Rule := (event f).indicator 1

lemma bits_meas {f : Rule} (hf : Measurable f) : Measurable (bits f) :=
  measurable_const.indicator (event_meas hf)

lemma bits_bounds (f : Rule) (p) : bits f p ∈ Icc (0:ℝ) 1 := by
  simp [bits,indicator]; split <;> norm_num

lemma bits_alt {f : Rule} (ha : Alternating f) : Sharp.Compressed (bits f) := by
  intro a b c x y z h1 h2 h3
  have h := Bool.le_iff_imp.mp (ha h1 h2 h3)
  simp only [bits,event,indicator,mem_ofPred_eq,Pi.one_apply]
  split_ifs <;> try norm_num
  all_goals grind

lemma prefix_contact {f : Rule} (hf : Measurable f) {b : I} {τ : ℝ} (ht : 0 < τ)
    (hx : ∀ t : I, 0 < t → t ≤ b → τ*(Sharp.meanShell (bits f) t - (1-(t:ℝ))^2) ≤
      Sharp.overlapShell (bits f) t) :
    gainAt τ (event f) ≤ gainAt τ (event f ∩ Sharp.highTriple b) +
      τ * (1-(1-(b:ℝ))^3)/3 := by
  let s := event f
  let g : Sharp.Rule := s.indicator 1
  have hs : MeasurableSet s := event_meas hf
  have he : Sharp.pair g = (both s).indicator 1 := by
    funext p
    change s.indicator (1 : Tree.Triple → ℝ) (left p) * s.indicator 1 p.2 =
      (both s).indicator 1 p
    by_cases h₁ : left p ∈ s <;> by_cases h₂ : p.2 ∈ s
    · rw [indicator_of_mem h₁, indicator_of_mem h₂, indicator_of_mem (show p ∈ both s from ⟨h₁,h₂⟩)]
      simp
    · rw [indicator_of_notMem h₂, mul_zero,
        indicator_of_notMem (show p ∉ both s from fun h => h₂ h.2)]
    all_goals rw [indicator_of_notMem h₁, zero_mul,
        indicator_of_notMem (show p ∉ both s from fun h => h₁ h.1)]
  have h := Sharp.prefix_given (bits_meas hf) (bits_bounds f) ht hx
  change (∫ p in (Sharp.highTriple b)ᶜ, g p) - _ ≤
    1/τ * ∫ p in (Sharp.highQuad b)ᶜ, Sharp.pair g p at h
  have ht3 : MeasurableSet (Sharp.highTriple b) :=
    measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)
  have ht4 : MeasurableSet (Sharp.highQuad b) := measurableSet_Ioi.prod ht3
  have he' : both s ∩ Sharp.highQuad b = both (s ∩ Sharp.highTriple b) := by
    ext x; simp only [both,Sharp.highQuad,Sharp.highTriple,left,mem_inter_iff,mem_preimage,mem_prod]
    tauto
  rw [he, mass_outside (both_meas hs) ht4, he'] at h
  unfold g at h
  rw [mass_outside hs ht3,one_div,inv_mul_eq_div,le_div_iff₀ ht] at h
  unfold gainAt M J
  unfold s at h
  linarith only [h]


theorem positive_near_zero {f : Rule} (hf : Measurable f)
    {τ : ℝ} (ht : 0 < τ) (hm : ∀ x : ℝ, 0 < x → (gainMax x = 8*gamma*x^4 ↔ x ≤ τ))
    (hc : Sharp.Contact gamma τ (M (event f)) (J (event f)))
    {b : I} (hb : 0 < b) (hb' : b < 1) :
    ∃ t : I, 0 < t ∧ t ≤ b ∧ Sharp.overlapShell (bits f) t <
      τ*(Sharp.meanShell (bits f) t - (1-(t:ℝ))^2) := by
  by_contra! h
  have h₂ := prefix_contact hf ht h
  let s := event f ∩ Sharp.highTriple b
  have hs : MeasurableSet s := (event_meas hf).inter
    (measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi))
  have sub : s ⊆ Ioc b 1 ×ˢ Ioc b 1 ×ˢ Ioc b 1 :=
    fun p h => ⟨⟨h.2.1,p.1.2.2⟩,⟨h.2.2.1,p.2.1.2.2⟩,⟨h.2.2.2,p.2.2.2.2⟩⟩
  obtain ⟨g,hg,h₁,h₃⟩ := unscale hb' hs sub
  have ha := sub_pos.mpr (unitInterval.coe_lt_one.mpr hb')
  let x := τ/(1-(b:ℝ))
  have hx : 0 < x := div_pos ht ha
  have hx' : τ < x := (lt_div_iff₀ ha).mpr (by nlinarith [show 0 < (b:ℝ) from hb])
  have he : gainMax x < 8*gamma*x^4 :=
    lt_of_le_of_ne (supporting hx) (fun eq => hx'.not_ge ((hm x hx).mp eq))
  have h₄ := mul_lt_mul_of_pos_left (((opt x).2 g hg).trans_lt he) (pow_pos ha 4)
  have heq : (1-(b:ℝ))*x = τ := mul_div_cancel₀ _ ha.ne'
  change gainAt τ (event f) ≤ gainAt τ s + _ at h₂
  unfold gainAt at h₂ h₄
  rw [h₁,h₃,hc.1,← heq] at h₂
  linarith only [h₂,h₄]
