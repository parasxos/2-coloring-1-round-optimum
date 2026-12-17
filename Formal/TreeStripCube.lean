module

public import TreeStripBlocks
public import TreeStripWing

@[expose] public section


/-! A09. The simultaneous reset creates the prescribed high cube.
The outer decisions are unchanged at every earlier strip centre. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

namespace Layer
variable (c : Layer f g h l β) (b : Prefix f g h l p) (a : Endpoint f g e X s m)

lemma patch_keep {v : T}
    (hi : ¬ (v.2.1 ∈ Ioo (σ β) (σ l) ∧ v.2.2 ∈ Ioo (lowerCut g) (σ β)))
    (ho : ¬ (v.1 ∈ Ioo (σ β) (σ l) ∧ v.2.1 ∈ Ioo (lowerCut g) (σ β))) :
    extendRule g h l β v = h v := by
  simp only [extendRule,ResetData.rule,PairStep.patch,mem_prod,ite_eq_right hi,ite_eq_right ho]

lemma patch_in {v : T} (hi : v.2.1 ∈ Ioo (σ β) (σ l)) (hj : v.2.2 ∈ Ioo (lowerCut g) (σ β)) :
    extendRule g h l β v = true ↔ σ l < v.1 := by
  simp only [extendRule,ResetData.rule,PairStep.patch,mem_prod,hi,hj,true_and,ite_true,decide_eq_true_eq]

lemma patch_out {v : T} (hi : v.1 ∈ Ioo (σ β) (σ l)) (hj : v.2.1 ∈ Ioo (lowerCut g) (σ β)) :
    extendRule g h l β v = true ↔ lowerCut (flipOuter g) < v.2.2 := by
  have hn : v.2.1 ∉ Ioo (σ β) (σ l) := fun h => hj.2.not_gt h.1
  simp only [extendRule,ResetData.rule,PairStep.patch,mem_prod,hi,hj,hn,true_and,false_and,
    ite_true,ite_false,decide_eq_true_eq]

include c b
lemma from_right :
    ∀ᵐ v : T, lowerCut g < v.1 → v.2.1 ∈ Ioo (lowerCut g) (σ l) →
      lowerCut g < v.2.2 → (σ l < v.1 ∨ σ β < v.2.2) → h v = true := by
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.cube,c.cube,measurePreserving_fst.quasiMeasurePreserving.ae
    (volume.ae_ne (σ l)),mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v hp hc h₁ h₂ hx hi hj ht
  have he : σ l < v.1 ∨ σ l < v.2.2 → h v = true := by
    intro hh
    by_contra hb
    exact hi.2.not_gt ((hp hx hi.1 hj (hh.imp_right Or.inr)).mp hb).1
  rcases lt_or_gt_of_ne h₁ with hv|hv
  · rcases lt_or_gt_of_ne h₂ with hw|hw
    · exact hc ⟨hx,hv⟩ hi ⟨ht.resolve_left hv.not_gt,hw⟩
    exact he (.inr hw)
  exact he (.inl hv)

include a

theorem cube_ext :
    ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 → lowerCut g < v.2.2 →
      (σ β < v.1 ∨ σ β < v.2.1 ∨ σ β < v.2.2) →
      (extendRule g h l β v ≠ true ↔
        σ β < v.2.1 ∧ v.1 < (p.push l β).hi v.2.1 ∧ v.2.2 < (p.push l β).lo v.2.1) := by
  have hw : σ β < σ l := unitInterval.symm_lt_symm.mpr c.wider
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mr : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.cube,c.from_right b,mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l)),
    mp.quasiMeasurePreserving.ae (volume.ae_ne (σ β)),mr.quasiMeasurePreserving.ae
    (volume.ae_ne (σ β)),measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v hp hr h₁ h₂ h₃ h₄ hx hi hj ht
  rcases lt_or_gt_of_ne h₁ with hl|hl
  · simp only [Blocks.push,ite_eq_right hl.not_gt]
    rcases lt_or_gt_of_ne h₂ with hy|hy
    · refine iff_of_false ?_ (fun h => hy.not_gt h.1)
      rw [ne_eq,not_not]
      by_cases hY : v.1 ∈ Ioo (σ β) (σ l)
      · exact (patch_out hY ⟨hi,hy⟩).mpr ((order a).trans hj)
      rw [patch_keep (fun h => hy.not_gt h.1.1) (fun h => hY h.1)]
      apply hr hx ⟨hi,hl⟩ hj
      rcases ht with hh|hh
      · exact .inl (lt_of_le_of_ne (le_of_not_gt fun he => hY ⟨hh,he⟩) h₄.symm)
      exact .inr (hh.resolve_left hy.not_gt)
    rcases lt_or_gt_of_ne h₃ with hz|hz
    · rw [ne_eq,patch_in ⟨hy,hl⟩ ⟨hj,hz⟩,not_lt]
      exact ⟨fun h => ⟨hy,lt_of_le_of_ne h h₄,hz⟩,fun h => h.2.1.le⟩
    refine iff_of_false ?_ (fun h => hz.not_gt h.2.2)
    rw [ne_eq,not_not]
    rw [patch_keep (fun h => hz.not_gt h.2.2) (fun h => hy.not_gt h.2.2)]
    exact hr hx ⟨hi,hl⟩ hj (.inr hz)
  rw [patch_keep (fun h => hl.not_gt h.1.2) (fun h => (hw.trans hl).not_gt h.2.2),
    hp hx hi hj (.inr (.inl hl))]
  simp only [Blocks.push,hl,ite_true,hw.trans hl,true_and]

#print axioms cube_ext
end Layer
end Colouring.Continuum.Strip
