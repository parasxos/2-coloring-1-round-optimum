module

public import TreeChildShell
public import SharpSupportDirections

@[expose] public section


/-! W03. The variable density and its two disjoint supports. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ)

structure Shift (g : Rule) (l w : I) (r : ℝ) (F : I → ℝ) (m : ℝ) : Prop where
  bd : Bounded F
  mean : (∫ x, F x)=0
  total : (∫ x in H g l r,F x)=m
  supp : ∀ x, F x≠0 → x∈H g l r ∨ x∈E₁ l w

variable (b : Shift g l w r F m)

include a
lemma Board.sandwich {x:I} (hx : x∈H g l r ∨ x∈E₁ l w) : x∈Ioo (lowerCut g) w :=
  hx.elim (fun h => ⟨h.1.1,h.1.2.trans a.last⟩) (fun h => ⟨a.order.trans h.1,h.2⟩)

include b
omit a in
lemma Shift.onR : (∫ x in J g l,F x)=m := by
  rw [← b.total,← integral_indicator (H_meas _ _ _),← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : F x=0
  · simp [Set.indicator,hx]
  rcases b.supp x hx with h|h
  · rw [indicator_of_mem h,indicator_of_mem h.1]
  rw [indicator_of_notMem (show x∉J g l from fun p => h.1.not_gt p.2),
    indicator_of_notMem (show x∉H g l r from fun p => h.1.not_gt p.1.2)]

omit a in
lemma Shift.onE : (∫ x in E₁ l w,F x)= -m := by
  have he : (∫ x,F x) = ∫ x in H g l r ∪ E₁ l w,F x := by
    rw [← integral_indicator ((H_meas _ _ _).union measurableSet_Ioo)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : F x=0
    · simp [Set.indicator,h]
    exact (indicator_of_mem (show x∈H g l r ∪ E₁ l w from b.supp x h) _).symm
  rw [setIntegral_union (s := H g l r) (t := E₁ l w)
    (disjoint_left.mpr fun _ h h' => h'.1.not_gt h.1.2)
    measurableSet_Ioo b.bd.int.integrableOn b.bd.int.integrableOn,b.total,b.mean] at he
  linarith only [he]

omit a in
lemma Shift.constant {G : I → ℝ} {v:ℝ}
    (h : ∀ᵐ z:I, F z≠0 → G z=v) : (∫ z, F z*G z)=0 := by
  have h' : (∫ z, F z*G z) = ∫ z,F z*v := by
    apply integral_congr_ae
    filter_upwards [h] with z hz
    by_cases he : F z=0
    · rw [he,zero_mul,zero_mul]
    rw [hz he]
  rw [h',integral_mul_const,b.mean,zero_mul]

omit a in
lemma Shift.byPart {G : I → ℝ} {v:ℝ}
    (h : ∀ᵐ z:I, (z∈H g l r → G z=v) ∧ (z∈E₁ l w → G z=0)) :
    (∫ z,F z * G z)=m*v := by
  rw [← b.total,← integral_mul_const,← integral_indicator (H_meas _ _ _)]
  apply integral_congr_ae
  filter_upwards [h] with z hz
  by_cases he : F z=0
  · simp [Set.indicator,he]
  rcases b.supp z he with hu|hu
  · rw [hz.1 hu,indicator_of_mem hu]
  rw [hz.2 hu,mul_zero,indicator_of_notMem (show z∉H g l r from fun p => hu.1.not_gt p.1.2)]

omit a in
lemma Shift.exists_miss {G : I → Prop} {A : I → ℝ}
    (hv : (∫ z,F z*A z) ≠ 0) (he : ∀ᵐ z:I,G z)
    (hz : ∀ᵐ z:I,z∈E₁ l w → A z=0) :
    ∃ z, z∈H g l r ∧ A z≠0 ∧ G z := by
  by_contra! h
  apply hv
  apply b.constant (v:=0)
  filter_upwards [he,hz] with z hg hz hn
  rcases b.supp z hn with hm|hm
  · exact of_not_not fun h' => h z hm h' hg
  exact hz hm

#print axioms Shift.byPart
end Colouring.Continuum.Residual.Arms
