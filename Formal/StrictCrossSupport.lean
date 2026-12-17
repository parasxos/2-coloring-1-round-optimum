module

public import StrictCrossScore

@[expose] public section


/-! R07. Only interior high centres and first inputs change in the reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

variable {β : I} (ha : area f=0) (d : Wide g h l β)
open Strip.Layer
include a c ha d

lemma support : changed g h (extendRule g h l β) l := by
  have hw : σ β<σ l := unitInterval.symm_lt_symm.mpr d.wider
  have hq := gap a d
  have ht := Layer.order a
  filter_upwards [low_stop a c ha,c.upper_pin a,c.earlier a,c.low_out a,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ l)),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      (volume.ae_ne (lowerCut (flipOuter g)))),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      (volume.ae_ne (σ l)))] with v hp hu he ho h₁ h₂ h₃ h₄ hv
  by_cases hi : v.2.1∈Ioo (σ β) (σ l) ∧ v.2.2∈Ioo (lowerCut g) (σ β)
  · have hh := patch_in hi.1 hi.2 (v:=v) (h:=h)
    refine ⟨⟨?_,?_⟩,⟨hq.trans hi.1.1,hi.1.2⟩,ht.trans hi.2.1,hi.2.2.trans hw⟩
    · exact lt_of_le_of_ne (le_of_not_gt fun h => hv (Bool.eq_iff_iff.mpr (hh.trans
        (iff_of_false (h.trans (hq.trans hw)).not_gt (hp h (hq.trans hi.1.1)))))) h₁.symm
    exact lt_of_le_of_ne (le_of_not_gt fun h => hv ((hh.mpr h).trans
      (hu h (hq.trans hi.1.1) hi.1.2 hi.2.1).symm)) h₂
  by_cases hj : v.1∈Ioo (σ β) (σ l) ∧ v.2.1∈Ioo (lowerCut g) (σ β)
  · have hh := patch_out hj.1 hj.2 (v:=v) (h:=h)
    refine ⟨⟨hq.trans hj.1.1,hj.1.2⟩,⟨hj.2.1,hj.2.2.trans hw⟩,?_,?_⟩
    · exact lt_of_le_of_ne (le_of_not_gt fun h => hv (Bool.eq_iff_iff.mpr (hh.trans
        (iff_of_false h.not_gt (ho ((Layer.less_cut a).trans hj.2.1) h))))) h₃.symm
    exact lt_of_le_of_ne (le_of_not_gt fun h => hv ((hh.mpr (((ht.trans hq).trans hw).trans h)).trans
      (he (hq.trans hj.1.1) hj.2.1 ((hj.2.2.trans hw).trans h) h).symm)) h₄
  exact (hv (patch_keep hi hj)).elim

include b
lemma same_score : score g g (σ l) ≤ score g (extendRule g h l β) (σ l) := by
  obtain ⟨hm,ho⟩ := reset a c ha d
  rw [← unchanged c,← sub_nonneg,score_eq a b c ha hm (support a c ha d)]
  exact sub_nonneg.mpr (Split.val_max hm ho c.meas)

lemma on_gate : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 →
    extendRule g h l β v = true := by
  filter_upwards [support a c ha d,entry a b c] with v hv he hx hy
  exact (show extendRule g h l β v = h v from by
    by_contra ht;exact hy.1.2.not_gt (hv ht).2.1.1).trans (he hx hy)

#print axioms same_score


end Colouring.Continuum.CrossStrip
