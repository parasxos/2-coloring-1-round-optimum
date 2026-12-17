module

public import TreeDialCopy

@[expose] public section

open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Dial
open ZPlateau Strip Hessian PairStep ResetData
open Residual.Arms (at_first)
open Collapse (Bounded bbits)
variable {h k:Rule} {w:I→ℝ}
variable {E B C J₀ A Y Z:Set I} {s:I}

namespace Setup
variable (d:Setup h E B C A J₀)
include d


theorem across (Y Z:Set I) (my:MeasurableSet Y) (mz:MeasurableSet Z) (hd:Disjoint Y Z)
    (hy:Y⊆E) (hz:Z⊆E) :
    ∀ᵐ s:I,s∈E → ∀ᵐ v:T,s<v.1 → v.1∈Y → v.2.1∈Z → h v=h (s,v.2) := by
  filter_upwards [d.mono,d.rev,d.ordered] with s h₁ h₂ h₃ hs
  let R := Y∩Ioi s
  have hr : MeasurableSet R := my.inter measurableSet_Ioi
  have he : R⊆E := fun _ h=>hy h.1
  have hu : Disjoint R Z := hd.mono_left inter_subset_left
  let k := patch (R ×ˢ Z) h (left h s) (right h s)
  have hk : Measurable k := patch_meas (hr.prod mz) d.meas (d.left_meas s) (d.right_meas s)
  have ho : Optimal 0 k := by
    refine patch_optimal d.meas d.opt (d.left_meas s) (d.right_meas s) hr mz hu ?_ ?_
    · filter_upwards [h₁ hs] with v hv hx hy hz'
      exact by_contra (fun e => disjoint_left.mp d.ce
        ((hv hx.2 (he hx) (hz hy)).2 e) (he hz'))
    filter_upwards [h₃ hs] with v hv hx hy
    exact hv hx.2 (he hx) (hz hy)
  have hp : SafePatch h k R Z B C := by
    filter_upwards [h₁ hs,h₂ hs] with v hv hw
    by_cases h₀:v.2∈R ×ˢ Z
    · obtain ⟨hl,hh⟩ := hw h₀.1.2 (he h₀.1) (hz h₀.2)
      simp only [k,patch,ite_eq_left h₀,left]
      exact ⟨fun h₄ h₅ => ⟨hh (fun e => h₄ (e.symm.trans h₅)),h₀⟩,
        fun h₄ h₅ => (h₅ (Bool.le_iff_imp.mp hl h₄)).elim⟩
    by_cases h' : (v.1,v.2.1)∈R ×ˢ Z
    · obtain ⟨hl,hh⟩ := hv h'.1.2 (he h'.1) (hz h'.2)
      simp only [k,patch,ite_eq_right h₀,ite_eq_left h',right]
      exact ⟨fun h₄ h₅ => (h₄ (Bool.le_iff_imp.mp hl h₅)).elim,
        fun h₄ h₅ => ⟨h'.1,h'.2,hh (fun e => h₅ (e.trans h₄))⟩⟩
    simp only [k,patch,ite_eq_right h₀,ite_eq_right h']
    tauto
  filter_upwards [d.no_drop he hz hk ho hp,h₁ hs] with v hv hw ht hx hy'
  have ha : v.2∉R ×ˢ Z := fun he => disjoint_left.mp hu he.1 hy'
  have hb : (v.1,v.2.1)∈R ×ˢ Z := ⟨⟨hx,ht⟩,hy'⟩
  rw [show k v=h (s,v.2) from by simp only [k,patch,ite_eq_right ha,ite_eq_left hb,right]] at hv
  exact Bool.eq_iff_iff.mpr ⟨hv,Bool.le_iff_imp.mp (hw ht (hy hx) (hz hy')).1⟩

theorem same :
    ∀ᵐ s:I,s∈E → ∀ᵐ v:T,s<v.1 → v.1∈E → v.2.1∈E → h v=h (s,v.2) := by
  let L:=fun z:ℚ=> E∩{x:I|(x:ℝ)<z}
  let R:=fun z:ℚ=> E∩{x:I|(z:ℝ)<x}
  have ml (z:ℚ) : MeasurableSet (L z) :=
    d.me.inter (measurableSet_lt measurable_subtype_coe measurable_const)
  have mr (z:ℚ) : MeasurableSet (R z) :=
    d.me.inter (measurableSet_lt measurable_const measurable_subtype_coe)
  have hd (z:ℚ) : Disjoint (L z) (R z) :=
    disjoint_left.mpr fun x h h' => (show (x:ℝ)<z from h.2).not_gt h'.2
  have hn : ∀ᵐ p:Pair,p.1≠p.2 := by
    have hh : MeasurableSet {p:Pair|p.1≠p.2} := (measurableSet_eq_fun measurable_fst measurable_snd).compl
    exact (Measure.ae_prod_iff_ae_ae hh).mpr (Eventually.of_forall fun x =>
      (volume.ae_ne x).mono fun _ he => ne_comm.mp he)
  filter_upwards [ae_all_iff.mpr fun z=>d.across (L z) (R z) (ml z) (mr z) (hd z)
    inter_subset_left inter_subset_left,ae_all_iff.mpr fun z=>d.across (R z) (L z) (mr z) (ml z)
      (hd z).symm inter_subset_left inter_subset_left] with s hl hr hs
  filter_upwards [ae_all_iff.mpr fun z=>hl z hs,ae_all_iff.mpr fun z=>hr z hs,
    at_first hn] with v hi hj hh ht hx hy
  rcases lt_or_gt_of_ne hh with h|h
  · obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (show (v.1:ℝ)<v.2.1 from h)
    exact hi z ht ⟨hx,hz⟩ ⟨hy,hz'⟩
  obtain ⟨z,hz,hz'⟩ := exists_rat_btwn (show (v.2.1:ℝ)<v.1 from h)
  exact hj z ht ⟨hx,hz'⟩ ⟨hy,hz⟩

#print axioms same
end Setup
end Colouring.Continuum.Dial
