module

public import Moments
public import TreeContact

@[expose] public section


/-!
F09 and F10 of verification/review-v1/DAG.md. The transfer to the binary
score assumes a contact. The final obstruction also requires B02.
-/
open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

theorem asymmetric_feasible {f : Event} (hf : MeasurableSet f) {u b τ D : ℝ}
    (hu : 0 < u) (hu' : u < 1/2) (hb : b*τ = u)
    (hb' : 0 < b) (hb'' : b < 1/2) (hd : 0 ≤ D) (hd' : D ≤ u) :
    Sharp.asymmetric u b (M f) (J f) (hinge τ f) D ∈ uniformScores := by
  obtain ⟨g,A,hg,ha,hm,hj,hx⟩ := oriented_test hf τ
  obtain ⟨h,hh,he⟩ := asymmetric_event hg ha hu hu' hb hb' hb'' hd hd'
  rw [hm,hj,hx] at he
  rw [← he]
  exact Continuum.event_score hh

theorem binary_feasible {f : Event} (hf : MeasurableSet f) {γ u b τ : ℝ}
    (hu : 0 < u) (hu' : u < 1/2) (hb : b*τ = u)
    (hb' : 0 < b) (hb'' : b < 1/2)
    (ht : τ*(M f-1/3)-J f = 8*γ*τ^4) :
    Sharp.binary γ u ∈ uniformScores := by
  have h := asymmetric_feasible hf hu hu' hb hb' hb'' (le_refl 0) hu.le
  rwa [Sharp.displacement _ _ hb ht, mul_zero, zero_mul, sub_zero] at h

theorem transfer {f : Event} (hf : MeasurableSet f) {γ u b τ : ℝ}
    (hu : 0 < u) (hu' : u < 1/2) (hb : b*τ = u)
    (hb' : 0 < b) (hb'' : b < 1/2)
    (ht : τ*(M f-1/3)-J f = 8*γ*τ^4)
    (hgap : 0 < τ/2-M f+hinge τ f) :
    ∃ p ∈ uniformScores, p < Sharp.binary γ u := by
  obtain ⟨D,hd,hd',_,he⟩ :=
    Sharp.strict_transfer hu (by linarith) hb hb' hb'' ht hgap
  exact ⟨_,asymmetric_feasible hf hu hu' hb hb' hb'' hd.le hd',he⟩

theorem contact_obstruction {f : Event} (hf : MeasurableSet f) {γ u b τ : ℝ}
    (hu : 0 < u) (hu' : u < 1/2) (hb : b*τ = u)
    (hb' : 0 < b) (hb'' : b < 1/2)
    (ht : τ*(M f-1/3)-J f = 8*γ*τ^4)
    (hB : completedIidOptimum (volume : Measure I) = Sharp.binary γ u) :
    hinge τ f ≤ M f - τ/2 := by
  by_contra! h
  obtain ⟨p,hp,hlt⟩ := transfer hf hu hu' hb hb' hb'' ht (by linarith)
  have he : BddBelow uniformScores := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g,_,rfl⟩
    exact integral_nonneg (fun _ => by unfold edgeValue; split <;> norm_num)
  rw [← hB] at hlt
  exact hlt.not_ge (csInf_le he hp)

end Colouring.Tree
#print axioms Colouring.Tree.asymmetric_feasible
#print axioms Colouring.Tree.binary_feasible
#print axioms Colouring.Tree.transfer
#print axioms Colouring.Tree.contact_obstruction
