module

public import RemovalScore

@[expose] public section


/-! E01. The score of a binary trial with the actual retained child
is bounded below by the unrestricted binary reference. The argument
uses only the upper quartic support, valid for every positive price. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree

theorem child_cube {f : Rule} (hf : Measurable f) {s : I} (hs : s < 1) :
    ∃ g : Event, MeasurableSet g ∧ g ⊆ cube (σ s) ∧
      M g = M (retained (event f) s) ∧ J g = J (retained (event f) s) := by
  have hr : MeasurableSet (retained (event f) s) :=
    (event_meas hf).inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  obtain ⟨r,hr',em,ej⟩ := unscale hs hr inter_subset_right
  have hp : (0:I) < σ s := show (0:ℝ) < 1-(s:ℝ) from sub_pos.mpr hs
  obtain ⟨g,hg,hc,hm,hj⟩ := extension hp le_rfl hr'
  rw [sub_self,zero_div,add_zero] at hm
  exact ⟨g,hg,hc,hm.trans em.symm,hj.trans ej.symm⟩

theorem child_bound {f : Rule} (hf : Measurable f) {s : I} (hs : 2*(s:ℝ) < 1) :
    let w := (s:ℝ)
    let g := retained (event f) s
    Sharp.binary gamma (1-2*w) ≤ 1-2*(M g-J g + w-w^2+w^3-w^4) := by
  have hp : s < 1 := unitInterval.coe_lt_one.mp (by linarith)
  obtain ⟨g,hg,hc,hm,hj⟩ := child_cube hf hp
  have hz : 0 < 2*(σ s:ℝ)-1 := by change 0 < 2*(1-(s:ℝ))-1; linarith
  have hu := support_on_cube hz (flip_meas (σ s) hg) (flip_sub (σ s) g)
  have he := split_identity hg hc
  rw [costOf,jump_M (show σ s ≤ (1:I) from (σ s).2.2) hc,
    jump_J (show σ s ≤ (1:I) from (σ s).2.2) hc,hm,hj,
    show ((1:I):ℝ) = 1 from rfl,show (σ s:ℝ) = 1-(s:ℝ) from rfl,
    show 2*(1-(s:ℝ))-1 = 1-2*(s:ℝ) by ring] at he
  rw [show (σ s:ℝ) = 1-(s:ℝ) from rfl,show 2*(1-(s:ℝ))-1 = 1-2*(s:ℝ) by ring] at hu
  dsimp only
  linarith only [he,hu]

#print axioms child_bound
end Colouring.Continuum.Removal
