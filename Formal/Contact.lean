module

public import Envelope

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

lemma gain_lip (x y : ℝ) : gainMax x - gainMax y ≤ |x-y| := by
  obtain ⟨s,hs,he⟩ := (opt x).1
  have hm : |M s-1/3| ≤ 1 := by
    have h₀ : 0 ≤ M s := measureReal_nonneg
    have h₁ : M s ≤ 1 := measureReal_le_one
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  calc
    _ ≤ gainAt x s - gainAt y s := sub_le_sub he.ge ((opt y).2 s hs)
    _ = (x-y)*(M s-1/3) := by unfold gainAt; ring
    _ ≤ _ := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hm)

theorem gain_continuous : Continuous gainMax := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one,one_mul]
  exact abs_sub_le_iff.mpr ⟨gain_lip x y,by simpa only [abs_sub_comm y x] using gain_lip y x⟩

lemma downward {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x)
    (hx : gainMax x = 8*gamma*x^4) : gainMax y = 8*gamma*y^4 := by
  have hp := hy.trans_le hyx
  have h := monotone_scale x (a := y/x) (by positivity) (div_le_one_of_le₀ hyx hp.le)
  rw [div_mul_cancel₀ _ hp.ne', hx] at h
  exact le_antisymm (supporting hy) (le_trans (le_of_eq (by field_simp)) h)

lemma strict_one : gainMax 1 < 8*gamma := by
  obtain ⟨s,hs,he⟩ := (opt 1).1
  have h := unitInterval_rule_of_finite 7 finite_bound (decoder_meas hs).nullMeasurable
  rw [decoder_score hs] at h
  unfold gainAt at he
  linarith [gamma_lower,gamma_bounds.1]

lemma contact_rule {x : ℝ} (hx : 0 < x) (h : gainMax x = 8*gamma*x^4) :
    ∃ f : Rule, Measurable f ∧ Alternating f ∧ Sharp.Contact gamma x (M (event f)) (J (event f)) := by
  obtain ⟨f,hf,ha,hmax⟩ := price_selection x
  obtain ⟨s,hs,he⟩ := (opt x).1
  refine ⟨f,hf,ha,?_,universal_support (event_meas hf)⟩
  apply le_antisymm (universal_support (event_meas hf) _ hx)
  unfold gainAt at he
  linarith only [he,hmax s hs,h]

lemma contact_price {x : ℝ} (hx : 0 < x) (h : gainMax x = 8*gamma*x^4) : x < 0.91501 := by
  have hu : x < 1 := by
    by_contra! h'
    have hh := downward (by norm_num : (0:ℝ) < 1) h' h
    linarith [strict_one]
  obtain ⟨f,hf,_,hc⟩ := contact_rule hx h
  obtain ⟨hm,hj,_⟩ := hc.moments hx
  have hl := unitInterval_rule_of_finite 7 finite_bound (decoder_meas (event_meas hf)).nullMeasurable
  rw [decoder_score (event_meas hf),hm,hj] at hl
  by_contra! h'
  let a : ℝ := 0.91501
  have ha : 0 < a := by unfold a; norm_num
  have hb : 0 ≤ x-a := sub_nonneg.mpr h'
  have hu' := sub_pos.mpr hu
  have hp : a^3*(4-3*a) ≤ x^3*(4-3*x) := by
    have eq : x^3*(4-3*x) - a^3*(4-3*a) =
        (x-a)*4*(1-x)*(x^2+x*a+a^2)+(x-a)^2*(x^2+2*x*a+3*a^2) := by ring
    rw [← sub_nonneg,eq]
    positivity
  have hg : 0.006019297417 ≤ gamma := gamma_bounds.1.le.trans gamma_lower
  have hl' := mul_le_mul hg hp (show 0 ≤ a^3*(4-3*a) by unfold a; norm_num) (by linarith)
  unfold a at hl'
  linarith only [hl',hl]

/-- First contact in reciprocal price is the *largest* touching price. -/
theorem first_contact :
    ∃ τ : ℝ, 8/9 ≤ τ ∧ τ < 0.91501 ∧
      (∀ x : ℝ, 0 < x → (gainMax x = 8*gamma*x^4 ↔ x ≤ τ)) ∧
      ∃ f : Rule, Measurable f ∧ Alternating f ∧
        Sharp.Contact gamma τ (M (event f)) (J (event f)) := by
  let S := Icc (8/9 : ℝ) 1 ∩ {x | gainMax x = 8*gamma*x^4}
  have hs : IsCompact S := isCompact_Icc.inter_right (isClosed_eq gain_continuous (by fun_prop))
  have hn : S.Nonempty := ⟨8/9,⟨le_rfl,by norm_num⟩,quartic (by norm_num) le_rfl⟩
  obtain ⟨τ,⟨⟨hl,hu⟩,he⟩,hm⟩ := hs.exists_isMaxOn hn continuous_id.continuousOn
  have hp : 0 < τ := by linarith
  refine ⟨τ,hl,contact_price hp he,?_,contact_rule hp he⟩
  intro x hx
  refine ⟨fun h => ?_, fun h => downward hx h he⟩
  rcases le_total x (8/9) with hh|hh
  · exact hh.trans hl
  · exact hm (show x ∈ S from ⟨⟨hh,by linarith [contact_price hx h]⟩,h⟩)

end Colouring.Continuum
#print axioms Colouring.Continuum.first_contact
