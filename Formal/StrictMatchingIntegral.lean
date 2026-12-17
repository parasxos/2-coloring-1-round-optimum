module

public import StrictMatchingShell

@[expose] public section

/-!
Integrating the two bounds for the actual shell excess. The pointwise counts
are a.e. hypotheses. They need no continuity or stationarity assumption.
-/
namespace Colouring.Matching
open MeasureTheory Set
noncomputable section

def ShellBounds (σ : ℝ → ℝ) (T d r : ℝ) : Prop :=
  ∀ᵐ l : ℝ, 0 ≤ l → l ≤ T →
    (l ≤ L d → σ l ≤ d^2/4 + (1+l)*r) ∧ (L d ≤ l → σ l ≤ d^2/4)

theorem shellIntegral {σ : ℝ → ℝ} {T d r : ℝ}
    (ht : 0 ≤ T) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hi : IntervalIntegrable σ volume 0 T) (hs : ShellBounds σ T d r) :
    (∫ l in (0:ℝ)..T, σ l) ≤ T*d^2/4 + C d*r := by
  let m := min T (L d)
  have hl : 0 ≤ L d := by unfold L; positivity
  have hm : 0 ≤ m := le_min ht hl
  have hmt : m ≤ T := min_le_left _ _
  have hml : m ≤ L d := min_le_right _ _
  have hi₀ : IntervalIntegrable σ volume 0 m := hi.mono_set (by
    rw [uIcc_of_le hm,uIcc_of_le ht]
    exact Icc_subset_Icc le_rfl hmt)
  have hi₁ : IntervalIntegrable σ volume m T := hi.mono_set (by
    rw [uIcc_of_le hmt,uIcc_of_le ht]
    exact Icc_subset_Icc hm le_rfl)
  let f := fun l : ℝ => (d^2/4 + r) + l*r
  have hf : Continuous f := by unfold f; fun_prop
  have a : (∫ l in (0:ℝ)..m, σ l) ≤ ∫ l in (0:ℝ)..m, f l := by
    apply intervalIntegral.integral_mono_ae_restrict hm hi₀ (hf.intervalIntegrable _ _)
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hs] with l el hl
    have e := (el hl.1 (hl.2.trans hmt)).1 (hl.2.trans hml)
    unfold f
    linarith only [e]
  have b : (∫ l in m..T, σ l) ≤ ∫ _ in m..T, d^2/4 := by
    rcases le_total T (L d) with e|e
    · rw [show m = T from min_eq_left e]
      simp
    · apply intervalIntegral.integral_mono_ae_restrict hmt hi₁ intervalIntegrable_const
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hs] with l el hl'
      exact (el (hm.trans hl'.1) hl'.2).2 ((min_eq_right e).ge.trans hl'.1)
  unfold f at a
  rw [intervalIntegral.integral_add intervalIntegrable_const
      (((by fun_prop : Continuous (fun l : ℝ => l*r))).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_mul_const, integral_id,
    smul_eq_mul] at a
  rw [intervalIntegral.integral_const, smul_eq_mul] at b
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
  unfold C
  linarith only [a,b,mul_le_mul_of_nonneg_right hml hr,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hm hml 2) hr]

#print axioms shellIntegral
end
end Colouring.Matching
