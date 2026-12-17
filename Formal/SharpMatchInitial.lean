module

public import StrictMatchFresh
public import TreeSegmentHighBits
public import TreeStripBase

@[expose] public section


/-! K07. A genuine first block of the normalized representative
follows from its full terminal rectangle and the dual trace. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
open WeightedLayer (plateauLength plateauRank)


lemma own_guard (hg:Measurable g) : WeightedLayer.Guard g g := by
  filter_upwards [pair_bits hg] with v hv h
  exact h.elim hv.1 hv.2

include a
theorem initial (hd:Swap.Ready g r) (hw:plateauRank g=lowerCut g)
    (hb:plateauLength (flipOuter g)<coreF g r) :
    Fresh g g r (σ (plateauRank (flipOuter g))) (Blocks.single (plateauRank (flipOuter g))) := by
  let m:=plateauRank (flipOuter g)
  have hq : lowerCut g < m:=hw.symm.trans_lt hd.order
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have mr : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have high : ∀ᵐ v : T, lowerCut g < v.1 → m < v.2.2 → g v = true := by
    filter_upwards [hd.bitR,mr.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
      with v hv hn hx hz
    have hu : upperCut g < (v.1:ℝ) := hd.closed.trans_lt (show plateauRank g < v.1 from hw.trans_lt hx)
    rw [hv hz,upper_after_cut hd.fit.alt hu]
    exact lt_of_le_of_ne v.2.1.2.2 hn
  have low : ∀ᵐ v : T, lowerCut (flipOuter g) < v.2.2 → v.2.2 < m →
      (m < v.1 ∨ m < v.2.1) → (g v = true ↔ v.2.1 < m) := by
    filter_upwards [hd.bitL,mp.quasiMeasurePreserving.ae hd.fit.band,
      measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
      with v hv h₁ hn hz hz' ht
    have hh := h₁ ⟨hz,hz'⟩
    rcases ht with hx|hi
    · rw [hv hx,hh]
    refine iff_of_false ?_ hi.not_gt
    intro ht
    exact hi.not_ge (((threshold_of_bit (flipOuter_alt hd.fit.alt)
      (show flipOuter g (v.2.2,v.2.1,v.1) = true from ht)).trans
      (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.1.2.2 hn))).trans_eq hh)
  refine ⟨Uniform.single m,hb.le,hd.fit.meas,own_guard hd.fit.meas,rfl,?_,?_,?_,
    Eventually.of_forall fun _ _ => rfl⟩
  · rw [unitInterval.symm_symm]
    filter_upwards [low,high,mp.quasiMeasurePreserving.ae (volume.ae_ne m),
      mr.quasiMeasurePreserving.ae (volume.ae_ne m),
      measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I))]
      with v hl hu hn hn' hon hx _ hz ht
    rcases lt_or_gt_of_ne hn with hj|hj
    · have h₁ := hl (a.pins.order.trans hz) hj (ht.imp_right (fun hs => hs.resolve_right hj.not_gt))
      rw [ne_eq,h₁,not_lt]
      exact ⟨fun h => ⟨lt_of_le_of_ne h hn'.symm,lt_of_le_of_ne v.1.2.2 hon,hj⟩,fun h => h.1.le⟩
    exact iff_of_false (not_not.mpr (hu hx hj)) (fun h => hj.not_gt h.2.2)
  · rw [unitInterval.symm_symm]
    filter_upwards [low] with v hv _ _ hz hz' ht
    rw [hv hz (hz'.trans hq) ht]
    exact ⟨fun hi => ⟨ht.resolve_right hi.not_gt,hi⟩,fun h => h.2⟩
  rw [unitInterval.symm_symm]
  filter_upwards [hd.bitL,mp.quasiMeasurePreserving.ae hd.band_flip] with v hv he hx _ hi hz
  exact (hv hx).mpr ((hi.trans hq).trans_le (he hz))

#print axioms initial
end Colouring.Continuum.Residual.Arms.Step
