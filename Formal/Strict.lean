module

public import StrictPair
public import StrictCount
public import Bridge

@[expose] public section


/-!
A strict unrestricted lower bound. We compare k pairs of shells in a table
of size 100000 k. Sampling then costs only 6 n³ in an n⁴ count. Choosing
one sufficiently large size suffices for a uniform bound on the infimum.
-/

open MeasureTheory
open scoped unitInterval
namespace Colouring.Strict
open Finset
open scoped Classical
noncomputable section

variable {n k : ℕ} {f : Rule n}

theorem deficit_pair (hf : Alt f) (hn : n = 100000*k) (hk : 0 < k)
    {l t : Fin n} (hl : l.val < k) (ht : t.val = l.val + 9000*k) :
    (k:ℝ)^3 ≤ 2*10^40*(deficit f l + deficit f t) := by
  by_contra! h
  have a : 2*10^40*deficit f l < (k:ℝ)^3 := by linarith only [h,deficit_nonneg hf t]
  have b : 2*10^40*deficit f t < (k:ℝ)^3 := by linarith only [h,deficit_nonneg hf l]
  obtain ⟨A⟩ := smallFrame hf hn hk (by omega) a
  obtain ⟨B⟩ := smallFrame hf hn hk (by omega) b
  exact conflict hf hn hk hl ht A B

private theorem partialSum (hf : Alt f) (g : Fin k → Fin n) (hg : Function.Injective g) :
    (∑ i, deficit f (g i)) ≤ ∑ j, deficit f j := by
  rw [← sum_image (f:=deficit f) (s:=univ) hg.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => deficit_nonneg hf i)

theorem deficit_total (hf : Alt f) (hn : n = 100000*k) (hk : 0 < k) :
    (k:ℝ)^4 ≤ 4*10^40 * ∑ j, deficit f j := by
  let a : Fin k → Fin n := fun i => ⟨i.val,by omega⟩
  let b : Fin k → Fin n := fun i => ⟨i.val+9000*k,by omega⟩
  have h := sum_le_sum (s:=univ) (fun i _ => deficit_pair hf hn hk
    (l:=a i) (t:=b i) i.isLt rfl)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,sum_add_distrib] at h
  have ha := partialSum hf a (fun x y he => Fin.ext (congrArg (@Fin.val n) he))
  have hb := partialSum hf b (by
    intro x y he
    have := congrArg Fin.val he
    simp only [b] at this
    omega)
  nlinarith only [ha,hb,h]

theorem bonus_margin (hf : Alt f) (hn : n = 100000*k) (hk : 0 < k) :
    27 * total (bonus f) + (k:ℝ)^4 / (4*10^40) ≤ 6 * total (@shell4 n) + 3 * (n:ℝ)^3 := by
  have d := deficit_total hf hn hk
  unfold deficit at d
  rw [sum_sub_distrib,← mul_sum] at d
  have eq (l : Fin n) : Fintype.card (Vert l) =
      (univ.filter fun i : Fin n => l < i ∧ i < l.rev).card := Fintype.card_subtype _
  simp only [eq] at d
  unfold total
  have h := shell_cube_le (n:=n)
  unfold total at h
  linarith only [d,h]

theorem cost_margin (hn : n = 100000*k) (hk : 0 < k) (F : Rule n) :
    (13/54:ℝ) * n^4 + (k:ℝ)^4 / (54*10^40) - 7*(n:ℝ)^3 ≤ cost F := by
  obtain ⟨g,hg,hcost⟩ := finite_compression F
  refine le_trans ?_ hcost
  have B := baseline_bound g
  rw [reverse_ascend] at B
  have h : 0 ≤ (n:ℝ)^3 := by positivity
  linarith only [B, loss_bound g hg, folding g, folding (dual g), six_bound g,
    bonus_margin hg hn hk, shell_half_le (n := n), inc_lower (n := n), inc_upper (n := n), h]

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem iid_margin {f : X × X × X → Bool} (hf : AEMeasurable f (μ.prod (μ.prod μ))) :
    (13/54:ℝ) + 1/10^63 ≤ agreement μ f := by
  have he := finite_to_iid_estimate μ hf.measurable_mk _
    (cost_margin (n:=10^77) (k:=10^72) (by norm_num) (by norm_num))
  have eq : agreement μ f = agreement μ (hf.mk f) :=
    integral_congr_ae (edgeValue_congr_ae μ hf.ae_eq_mk)
  rw [eq]
  push_cast at he
  linarith only [he]

theorem optimum_margin : (13/54:ℝ) + 1/10^63 ≤ completedIidOptimum μ := by
  apply le_csInf
  · exact ⟨_, fun _ => false, measurable_const.nullMeasurable, rfl⟩
  · rintro p ⟨f, hf, rfl⟩
    exact iid_margin μ hf.aemeasurable
end

theorem optimum_strict : (13/54:ℝ) < completedIidOptimum (volume : Measure I) := by
  exact lt_of_lt_of_le (by norm_num) (optimum_margin volume)

theorem flin_margin :
    ENNReal.ofReal ((13/54:ℝ) + 1/10^63) ≤ Distributed2Coloring.ClassicalAlgorithm.pStar := by
  rw [flin_optimum]
  exact ENNReal.ofReal_le_ofReal (optimum_margin volume)

theorem flin_strict :
    ENNReal.ofReal (13/54 : ℝ) < Distributed2Coloring.ClassicalAlgorithm.pStar := by
  rw [flin_optimum]
  exact ENNReal.ofReal_lt_ofReal_iff (lt_trans (by norm_num) optimum_strict) |>.mpr optimum_strict

#print axioms iid_margin
#print axioms optimum_margin
#print axioms optimum_strict
#print axioms flin_margin
#print axioms flin_strict
end
end Colouring.Strict
