module

public import StrictEulerArms
public import SharpEulerRaw

@[expose] public section


/-! R10. Both ordered arms, their missing area and an arbitrary nonincreasing defect on the larger arm. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def H (g:Rule) (l:I) (r:ℝ) := {y:I| y∈Strip.J g l ∧ (σ l:ℝ)-r<(y:ℝ)}
def E (g:Rule) (l:I) := α g l*β g l-dM g l
def avg (g:Rule) (l:I) (R:I→ℝ) :=
  (∫ y in H g l (height g l+Large.gap g),R y)/(height g l+Large.gap g)
def leftCost (g:Rule) (l y:I) := cols g l-P₀ g l y
def rightCost (g:Rule) (l x:I) := rows g l-kLength g l x

lemma H_meas (g:Rule) (l:I) (r:ℝ) : MeasurableSet (H g l r) :=
  measurableSet_Ioo.inter (measurableSet_lt measurable_const measurable_subtype_coe)

lemma H_mass {r:ℝ} (hr:0≤r) (hu:r≤Strip.L g l) : volume.real (H g l r)=r := by
  let w:I := ⟨(σ l:ℝ)-r,by unfold Strip.L at hu; linarith only [hu,show 0≤q g from (lowerCut g).2.1],
    (sub_le_self _ hr).trans (σ l).2.2⟩
  have hw : lowerCut g≤w := show q g≤(σ l:ℝ)-r from by unfold Strip.L at hu;linarith
  have he : H g l r=Ioo w (σ l) :=
    Set.ext fun y => ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hw.trans_lt h.1,h.2⟩,h.1⟩⟩
  rw [he,massIoo (show w≤σ l from sub_le_self _ hr),show (w:ℝ)=(σ l:ℝ)-r from rfl,sub_sub_cancel]

lemma H_sub {r r':ℝ} (h:r≤r') : H g l r ⊆ H g l r' :=
  fun _ hx => ⟨hx.1,(sub_le_sub_left h _).trans_lt hx.2⟩
lemma H_J (g:Rule) (l:I) (r:ℝ) : H g l r ⊆ J g l := fun _ h => h.1

lemma α_cap (g:Rule) (l:I) : α g l≤Strip.L g l := sub_le_self _ measureReal_nonneg
lemma β_cap (g:Rule) (l:I) : β g l≤Strip.L g l := sub_le_self _ measureReal_nonneg

include a
lemma M_strict (hx:x∈H g l (α g l)) : 0<M g l x := by
  refine lt_of_le_of_ne (M_pos a.flat.meas (hx.1.1.trans hx.1.2).le x) ?_
  intro h
  have he : x∈F g l := ⟨hx.1,(sub_eq_zero.mp h.symm).symm⟩
  have h₁ : (x:ℝ)-q g≤rows g l := row_location a.flat.meas a.flat.alt he
  have h₂ := hx.2
  unfold α Strip.L at h₂
  linarith only [h₁,h₂]

set_option maxHeartbeats 850000 in
lemma nA_strict (hy:y∈H g l (β g l)) : 0<nA g l y := by
  refine lt_of_le_of_ne (sub_nonneg.mpr (row_cap (flipOuter_meas a.flat.meas)
    (hy.1.1.trans hy.1.2).le y)) ?_
  intro h
  have he : y∈Strip.fullRows (lowerCut g) (σ l) (centralTrace (flipOuter g) l) :=
    ⟨hy.1,(sub_eq_zero.mp h.symm).symm⟩
  have h₁ : (y:ℝ)-q g≤cols g l := row_location (flipOuter_meas a.flat.meas) a.flat.flip.alt he
  have h₂ := hy.2
  unfold β Strip.L at h₂
  linarith only [h₁,h₂]

#print axioms H_mass


end Colouring.Continuum.Residual.Arms
