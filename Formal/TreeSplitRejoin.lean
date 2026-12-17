module

public import TreeSplitJoint

@[expose] public section


/-! A09. Merging adjacent blocks changes just the two sections of
the ordered pairs in the product of those blocks. Splitting there
recovers the original rule almost everywhere. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

def rejoin (g k : Rule) (r m d : I) :=
  ResetData.rule k (Ioo m r) (Ioo d m) (lowerCut g) d

lemma rejoin_meas (g : Rule) (r m d : I) (hk : Measurable k) :
    Measurable (rejoin g k r m d) := by
  rw [rejoin,ResetData.rule,← ResetData.decide_all,← ResetData.decide_add]
  exact PairStep.patch_meas (measurableSet_Ioo.prod measurableSet_Ioo) hk
    (ResetData.all_meas _) (ResetData.add_meas _)

lemma in_change {v : T} (hy : v.2.1 ∈ Ioo m r) (hz : v.2.2 ∈ Ioo d m) :
    rejoin g k r m d v = true ↔ lowerCut g < v.1 := by
  simp only [rejoin,ResetData.rule,PairStep.patch,mem_prod,hy,hz,true_and,ite_true,decide_eq_true_eq]

lemma out_change {v : T} (hx : v.1 ∈ Ioo m r) (hy : v.2.1 ∈ Ioo d m) :
    rejoin g k r m d v = true ↔ d < v.2.2 := by
  have hn : v.2.1 ∉ Ioo m r := fun h => hy.2.not_gt h.1
  simp only [rejoin,ResetData.rule,PairStep.patch,mem_prod,hx,hy,hn,true_and,false_and,ite_false,
    ite_true,decide_eq_true_eq]

lemma no_change {v : T} (h₁ : ¬ (v.2.1 ∈ Ioo m r ∧ v.2.2 ∈ Ioo d m))
    (h₂ : ¬ (v.1 ∈ Ioo m r ∧ v.2.1 ∈ Ioo d m)) : rejoin g k r m d v = k v := by
  simp only [rejoin,ResetData.rule,PairStep.patch,ite_eq_right
    (show v.2 ∉ Ioo m r ×ˢ Ioo d m from h₁),ite_eq_right
    (show (v.1,v.2.1) ∉ Ioo m r ×ˢ Ioo d m from h₂)]

namespace Joint
variable (j : Joint g k r m d)
include j

lemma old_in :
    ∀ᵐ v : T, v.2.1 ∈ Ioo m r → v.2.2 ∈ Ioo d m → (k v = true ↔ r < v.1) := by
  filter_upwards [j.center,j.first,measurePreserving_fst.quasiMeasurePreserving.ae
    (volume.ae_ne (lowerCut g)),measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne r)]
    with v he hp hn hr hi hz
  have hy := j.lower.trans hi.1
  rcases lt_or_gt_of_ne hn with hx|hx
  · exact iff_of_false (hp hx hy) ((((hx.trans j.gap).trans j.lower).trans j.upper).not_gt)
  have hc := he hx ⟨j.gap.trans hy,hi.2⟩ (j.gap.trans hz.1) (.inr (.inl hy))
  refine ⟨fun hb => lt_of_le_of_ne (le_of_not_gt fun h =>
    hc.mpr (.inl ⟨hi.1,h,hz.2⟩) hb) hr.symm,fun h => ?_⟩
  by_contra hb
  exact (hc.mp hb).elim (fun h' => h.not_gt h'.2.1) (fun h' => hi.1.not_gt h'.2.1)

lemma old_out :
    ∀ᵐ v : T, v.1 ∈ Ioo m r → v.2.1 ∈ Ioo d m →
    (k v = true ↔ lowerCut (flipOuter g) < v.2.2) := by
  have mr : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [j.center,j.wing,j.last,mr.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mr.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter g)))] with v hc hw he hn hm hx hi
  have hx' := j.lower.trans hx.1
  have hi' : v.2.1 ∈ Ioo (lowerCut g) r := ⟨j.gap.trans hi.1,hi.2.trans j.upper⟩
  refine ⟨fun hb => lt_of_le_of_ne (le_of_not_gt fun h => he hi'.1 h hb) hm.symm,fun hz => ?_⟩
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact (hw ⟨hx',hx.2⟩ hi' hz hl).mpr (.inl ⟨hx.1,hi.2⟩)
  by_contra hb
  exact ((hc (j.gap.trans hx') hi' hl (.inl hx')).mp hb).elim
    (fun h' => hi.2.not_gt h'.1) (fun h' => hx.1.not_gt h'.2.2.1)

theorem restore :
    k =ᵐ[volume] cut g (rejoin g k r m d) r (Ioo m r) (Ioo d m) := by
  filter_upwards [j.old_in,j.old_out] with v hi ho
  by_cases h₁ : v.2.1 ∈ Ioo m r ∧ v.2.2 ∈ Ioo d m
  · apply Bool.eq_iff_iff.mpr
    simp only [cut,ResetData.rule,PairStep.patch,mem_prod,h₁.1,h₁.2,true_and,ite_true,
      decide_eq_true_eq,hi h₁.1 h₁.2]
  by_cases h₂ : v.1 ∈ Ioo m r ∧ v.2.1 ∈ Ioo d m
  · apply Bool.eq_iff_iff.mpr
    have hn : v.2.1 ∉ Ioo m r := fun h => h₂.2.2.not_gt h.1
    simp only [cut,ResetData.rule,PairStep.patch,mem_prod,h₂.1,h₂.2,hn,false_and,ite_false,true_and,ite_true,
      decide_eq_true_eq,ho h₂.1 h₂.2]
  simp only [cut,ResetData.rule,PairStep.patch,ite_eq_right
    (show v.2 ∉ Ioo m r ×ˢ Ioo d m from h₁),ite_eq_right
    (show (v.1,v.2.1) ∉ Ioo m r ×ˢ Ioo d m from h₂),no_change h₁ h₂]

#print axioms restore
end Joint
end Colouring.Continuum.Strip.Split
