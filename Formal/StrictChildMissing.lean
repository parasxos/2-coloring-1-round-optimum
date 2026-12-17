module

public import StrictChildShell

@[expose] public section


/-!
E05. Simultaneous charge for a set of defective rows and for the
negative part of both exterior profits. In the case of fully missing
rows, the quadratic estimate already holds at the ordinary cutoff.
-/
open MeasureTheory Set Filter
noncomputable section
namespace Colouring.Sharp.Child.Shell

variable {X : Type*} [MeasurableSpace X] (S : Shell X) (ν : Measure X) [IsProbabilityMeasure ν]

lemma row_drop {D : Set X} (hd : MeasurableSet D)
    {c : ℝ} (hc : ∀ x ∈ D, S.row ν x ≤ c) :
    ν.real D*(1-c) ≤ S.missing ν := by
  have he : (∫ x, D.indicator (fun _ => 1-c) x ∂ν) ≤ ∫ x, 1-S.row ν x ∂ν := by
    refine integral_mono ((integrable_const _).indicator hd) ((integrable_const _).sub
      (S.row_int ν)) ?_
    intro x
    by_cases h : x ∈ D
    · rw [indicator_of_mem h]; exact sub_le_sub_left (hc _ h) _
    · rw [indicator_of_notMem h]; exact sub_nonneg.mpr (S.row_bounds ν x).2
  rw [integral_indicator hd,setIntegral_const,smul_eq_mul,integral_sub (integrable_const _)
    (S.row_int ν),integral_const,probReal_univ,one_smul] at he
  exact he

lemma no_full {D : Set X} (hd : MeasurableSet D)
    (hc : ∀ x ∈ D, S.U x = 0) : S.u ν ≤ 1-ν.real D := by
  have hi : Integrable S.U ν :=
    Integrable.of_bound S.hU.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (S.U' x).1]; exact (S.U' x).2)
  have he : S.u ν ≤ ∫ x, Dᶜ.indicator (1:X → ℝ) x ∂ν := by
    refine integral_mono hi ((integrable_const _).indicator hd.compl) ?_
    intro x
    by_cases h : x ∈ D
    · rw [hc _ h,indicator_of_notMem (show x ∉ Dᶜ from not_not.mpr h)]
    · rw [indicator_of_mem (show x ∈ Dᶜ from h)]
      exact (S.U' x).2
  rw [integral_indicator_one hd.compl,measureReal_compl hd,probReal_univ] at he
  exact he

lemma defect {D : Set X} {c z : ℝ} (hd : MeasurableSet D) (hz : 1.21 ≤ z)
    (hc : ∀ x ∈ D, S.row ν x ≤ c) (hu : ∀ x ∈ D, S.U x = 0)
    (ht : 1/z ≤ c) (hD : ν.real D ≤ 1-c) :
    (1-c)*(ν.real D)^2 + S.charges ν z ≤ S.deficit ν z := by
  have hb : 1/z ≤ 1-ν.real D := ht.trans (by linarith)
  have hv : S.v ν ≤ 1-ν.real D := by
    rcases D.eq_empty_or_nonempty with h|⟨x,hx⟩
    · simpa [h] using (S.v_bounds ν).2
    exact (S.row_bounds ν x).1.trans ((hc x hx).trans (by linarith))
  have h := S.triangle ν hz (S.no_full ν hd hu) hv hb
  have he := mul_le_mul_of_nonneg_left (S.row_drop ν hd hc) (measureReal_nonneg (s:=D) (μ:=ν))
  linarith only [h,he]

lemma ordinary {z : ℝ} (hz : 9/8 ≤ z) : 0 ≤ S.deficit ν z := by
  have e := (degree_shell (μ:=ν) S.hA S.hB S.hC S.hU S.hV S.A' S.B' S.C'
    S.U' S.V' S.AV S.CU S.UB S.VB).1
  have h₁ : 0 ≤ ∫ x, S.left ν x*S.col ν x ∂ν :=
    integral_nonneg fun x => mul_nonneg (S.left_bounds ν x).1
      ((S.u_bounds ν).1.trans (S.col_bounds ν x).1)
  have h₂ : 0 ≤ ∫ x, S.right ν x*S.row ν x ∂ν :=
    integral_nonneg fun x => mul_nonneg (S.right_bounds ν x).1
      ((S.v_bounds ν).1.trans (S.row_bounds ν x).1)
  have h := mul_le_mul_of_nonneg_right hz (add_nonneg h₁ h₂)
  unfold deficit missing left right row col at *
  linarith only [e,h]

lemma empty_rows {D : Set X} {z : ℝ} (hd : MeasurableSet D) (hz : 9/8 ≤ z)
    (hc : ∀ x ∈ D, S.row ν x = 0) (hu : ∀ x ∈ D, S.U x = 0) :
    (ν.real D)^2 ≤ S.deficit ν z := by
  rcases D.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simpa [h] using S.ordinary ν hz
  have hv : S.v ν = 0 := le_antisymm ((S.row_bounds ν x).1.trans_eq (hc _ hx)) (S.v_bounds ν).1
  have h := S.combined ν (z:=z) (by linarith)
  rw [hv,zero_mul,zero_add,show slope z 0 = 1 by simp [slope],mul_one] at h
  have e := S.row_drop ν hd (c:=0) fun i l => (hc i l).le
  rw [sub_zero,mul_one] at e
  have ne : 0 ≤ ν.real D := measureReal_nonneg
  have w : (ν.real D)^2 ≤ (1-S.u ν)*S.missing ν := by
    rw [sq]
    exact mul_le_mul (by linarith only [S.no_full ν hd hu]) e ne
      (sub_nonneg.mpr (S.u_bounds ν).2)
  exact w.trans ((le_add_of_nonneg_right (S.charges_nonneg ν z)).trans h)

theorem central {z : ℝ} (hz : 1.21 ≤ z) :
    min (1-1/z) (S.missing ν) * S.missing ν + S.charges ν z ≤ S.deficit ν z := by
  have hu := (mean_box (S.col_int ν) (S.col_bounds ν)).1
  rw [S.col_eq ν] at hu
  have hv := (mean_box (S.row_int ν) (S.row_bounds ν)).1
  have he := min_le_right (1-1/z) (S.missing ν)
  apply S.triangle ν hz
  · unfold missing at he ⊢
    linarith only [he,hu]
  · unfold missing at he ⊢
    linarith only [he,hv]
  · linarith only [min_le_left (1-1/z) (S.missing ν)]

#print axioms defect
#print axioms empty_rows
#print axioms central
end Colouring.Sharp.Child.Shell
