module

public import SharpHinges

@[expose] public section


/-! Unconditional B01 and a decomposition of the candidate gap. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring
open Colouring.Tree Continuum Sharp

theorem Continuum.Onset.certificate {τ : ℝ} {f : Continuum.Rule} (a : Onset τ f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    12/137 < d ∧ 0.242 < t ∧ q < 0.518 ∧ (q+t)/2 < 0.426 ∧
    (d ≤ 0.09845 → 0.262 < t) ∧ gamma ≤ 310405/50937984 ∧
    ∃ k, BinaryMinimum gamma k := by
  let s : I := ⟨1-τ, sub_nonneg.mpr a.lt.le, sub_le_self _ a.pos.le⟩
  have hs : (s:ℝ) = 1-τ := rfl
  exact a.bounds_of_high hs (a.high_rectangle hs)

theorem true_coefficient_bounds : gammaT ≤ gamma ∧ gamma ≤ 310405/50937984 := by
  obtain ⟨τ,f,a⟩ := onset_exists
  exact ⟨gamma_lower,a.certificate.2.2.2.2.2.1⟩

theorem binary_root : ∃! k, BinaryMinimum gamma k := by
  obtain ⟨τ,f,a⟩ := onset_exists
  obtain ⟨k,hk⟩ := a.certificate.2.2.2.2.2.2
  exact ⟨k,hk,fun x hx => hk.unique x (by linarith [hx.lower]) (by linarith [hx.upper]) hx.stationary⟩

/-- Two nonnegative errors. One is the difference of quartic coefficients,
the other is the excess agreement of the best binary split. -/
theorem binary_deficit {k : ℝ} (hk : BinaryMinimum gamma k) :
    binary gamma k ∈ uniformScores ∧
    completedIidOptimum (volume : Measure I) ≤ binary gamma k ∧
    16*(gamma-gammaT)*u^4 + 0.307*((u-k)/2)^2 +
      (binary gamma k - completedIidOptimum (volume : Measure I)) ≤
      treeValue - completedIidOptimum (volume : Measure I) := by
  refine ⟨hk.attainable.1,hk.attainable.2,?_⟩
  have h := hk.right u (by linarith [u_bounds.1]) (by linarith [u_bounds.2])
  have he : treeValue = binary gammaT u := treeValue_eq.trans (stationary_binary u_contact).symm
  rw [he]
  unfold binary at *
  linarith only [h]

theorem exact_iff_gaps {k : ℝ} (hk : BinaryMinimum gamma k) :
    Exact ↔ completedIidOptimum (volume : Measure I) = binary gamma k ∧ gamma = gammaT := by
  refine ⟨fun h => ?_,fun ⟨hB,hg⟩ =>
    exact_of_binary hB hk.lower (by linarith [hk.upper]) hk.stationary hg⟩
  have ht := (exact_consequences h parameters).1
  have hv : completedIidOptimum (volume : Measure I) = treeValue := ht.trans treeValue_eq.symm
  obtain ⟨_,hb,hg⟩ := binary_deficit hk
  have hu : 0 < u := by linarith [u_bounds.1]
  have hi : gamma = gammaT := by
    apply le_antisymm _ gamma_lower
    by_contra! h'
    linarith only [hv,hb,hg,sq_nonneg ((u-k)/2),mul_pos (sub_pos.mpr h') (pow_pos hu 4)]
  exact ⟨by rw [hi] at hg; linarith [sq_nonneg ((u-k)/2),show gamma = gammaT from hi,
    show binary gamma k = binary gammaT k by rw [hi]],hi⟩

theorem Continuum.Onset.no_excess {τ k : ℝ} {f : Continuum.Rule} (a : Onset τ f)
    (hk : BinaryMinimum gamma k)
    (hB : completedIidOptimum (volume : Measure I) = binary gamma k) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    (1-τ)*max (q*(1-q)-area f) (t*(1-t)-area (flipOuter f)) ≤ 1/3+32*gamma*τ^3-τ/2 := by
  have h := contact_obstruction (event_meas a.meas) (by linarith [hk.lower])
    (by linarith [hk.upper]) (div_mul_cancel₀ k a.pos.ne')
    (div_pos (by linarith [hk.lower]) a.pos)
    ((div_lt_iff₀ a.pos).mpr (by linarith [a.lower,hk.upper])) a.contact.1 hB
  rw [hinge,a.hinges.1,a.hinges.2,(a.contact.moments a.pos).1] at h
  dsimp only
  rw [mul_max_of_nonneg _ _ (sub_nonneg.mpr a.lt.le)]
  exact h

end Colouring
#print axioms Colouring.binary_root
#print axioms Colouring.true_coefficient_bounds
#print axioms Colouring.binary_deficit
#print axioms Colouring.exact_iff_gaps
#print axioms Colouring.Continuum.Onset.no_excess
