module

public import Envelope
public import TreeTransfer

@[expose] public section


/-!
S07. A canonical split has a low block of mass 1-s that outputs zero
internally and wins exactly at the middle site on mixed triples.
The high block is completely free. We put it on (0,s] by relabelling.
No structural assumption about an unrestricted minimizer enters here.
-/

open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree
open Colouring.Continuum

def costOf (f : Event) := 1-2*M f+2*J f
def binaryScores (s : I) := {p : ℝ | ∃ f : Event, MeasurableSet f ∧ f ⊆ cube s ∧
  p = costOf (jump s 1 f)}

theorem binary_subset (s : I) : binaryScores s ⊆ uniformScores := by
  rintro _ ⟨f,hf,_,rfl⟩
  exact event_score (jump_meas _ _ hf)

theorem support_on_cube {τ : ℝ} (ht : 0 < τ) {s : I} {g : Event}
    (hg : MeasurableSet g) (hs : g ⊆ cube s) :
    τ * (M g - (s:ℝ)^3/3) - J g ≤ 8*gamma*τ^4 := by
  have h := universal_support (erode_meas s 1 hg) τ ht
  rw [erode_J hs, erode_M (show s ≤ (1:I) from s.2.2) hs,
    show ((1:I):ℝ) = 1 from rfl] at h
  linarith

theorem support_on_cube_attained {τ : ℝ} (ht : 0 < τ) {s : I} (hw : 9/8*τ ≤ (s:ℝ)) :
    ∃ g : Event, MeasurableSet g ∧ g ⊆ cube s ∧
      τ * (M g - (s:ℝ)^3/3) - J g = 8*gamma*τ^4 := by
  let b : I := ⟨9/8*τ,by positivity,hw.trans s.2.2⟩
  have hb : (0:I) < b := show (0:ℝ) < 9/8*τ by positivity
  obtain ⟨f,hf,he⟩ := (opt (8/9)).1
  unfold gainAt at he
  rw [quartic (by norm_num) le_rfl] at he
  obtain ⟨g,hg,hs,hm,hj⟩ := extension hb (show b ≤ s from hw) hf
  refine ⟨g,hg,hs,?_⟩
  rw [hm,hj,show (b:ℝ) = 9/8*τ from rfl]
  linarith only [congrArg (fun x : ℝ => (9/8*τ)^4*x) he]

theorem split_identity {s : I} {f : Event} (hf : MeasurableSet f) (hs : f ⊆ cube s) :
    costOf (jump s 1 f) - Sharp.binary gamma (2*s-1) =
      2 * (8*gamma*(2*(s:ℝ)-1)^4 -
        ((2*(s:ℝ)-1)*(M (flip s f)-(s:ℝ)^3/3) - J (flip s f))) := by
  have hl : s ≤ (1:I) := s.2.2
  rw [costOf,jump_M hl hs,jump_J hl hs,flip_M hf hs,flip_J hf hs,
    show ((1:I):ℝ) = 1 from rfl,Sharp.binary]
  ring

theorem minimum_binary (s : I) (hl : 0 < 2*(s:ℝ)-1) (hh : 2*(s:ℝ)-1 ≤ 4/5) :
    IsLeast (binaryScores s) (Sharp.binary gamma (2*(s:ℝ)-1)) := by
  constructor
  · obtain ⟨g,hg,hs,he⟩ := support_on_cube_attained hl (s := s) (by linarith)
    refine ⟨flip s g,flip_meas _ hg,flip_sub _ _,?_⟩
    have H := split_identity (flip_meas s hg) (flip_sub s g)
    have hflip : flip s (flip s g) = g := by
      ext x
      have h : x ∈ g → x ∈ cube s := fun hx => hs hx
      simp only [flip,mem_sdiff]
      tauto
    rw [hflip,he] at H
    linarith only [H]
  · rintro p ⟨f,hf,hs,rfl⟩
    rw [← sub_nonneg,split_identity hf hs]
    exact mul_nonneg (by norm_num)
      (sub_nonneg.mpr (support_on_cube hl (flip_meas _ hf) (flip_sub _ _)))

theorem envelope_feasible {k : ℝ} (hl : 0 < k) (hh : k ≤ 4/5) :
    Sharp.binary gamma k ∈ uniformScores := by
  let s : I := ⟨(1+k)/2,by constructor <;> linarith⟩
  have h : 2*(s:ℝ)-1 = k := by change 2*((1+k)/2)-1 = k; ring
  exact h ▸ (binary_subset s (minimum_binary s (by linarith) (by linarith)).1)

end Colouring.Tree

#print axioms Colouring.Tree.minimum_binary
#print axioms Colouring.Tree.envelope_feasible
