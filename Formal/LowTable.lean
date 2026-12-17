module

public import LowInitial
public import TreeTrade

@[expose] public section


/-! P12 and P14. All twelve sections of the two endpoint classes.
The terminal interval can be strictly shorter than the top projection. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.FlatLow

variable {f : Rule} {s m : I}

lemma high_trace (ha : Alternating f)
    (hc : ∀ᵐ x:I, (x:ℝ) < upperCut f → upperTrace f x ≤ m) :
    ∀ᵐ x, ∀ j : I, m < j → j < 1 → (j < upperTrace f x ↔ highRank f < x) := by
  filter_upwards [hc,volume.ae_ne (highRank f)] with x he hn
  intro j hj hj'
  rcases hn.lt_or_gt with l|l
  · exact iff_of_false (not_lt.mpr ((he l).trans hj.le)) l.not_gt
  rw [upper_after_cut ha (show upperCut f < (x:ℝ) from l)]
  exact iff_of_true hj' l

theorem table (h : FlatLow f s) (a : Terminal f m)
    (_hL : upperCut f ≤ (m:ℝ)) (hM : upperCut (flipOuter f) ≤ (m:ℝ))
    (hr : ∀ᵐ x:I, (x:ℝ) < upperCut f → upperTrace f x ≤ m)
    (hv : ∀ᵐ x:I, (x:ℝ) < upperCut (flipOuter f) → upperTrace (flipOuter f) x ≤ m) :
    TradeTable f s m := by
  have rot : MeasurePreserving (fun p : T => (p.2.2,p.1,p.2.1)) volume volume :=
    Measure.measurePreserving_swap.comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)
  have sw : MeasurePreserving (fun p : T => (p.1,p.2.2,p.2.1)) volume volume :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have mi : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have mj : MeasurePreserving (fun p : T => p.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mx : MeasurePreserving (fun p : T => p.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have reg : ∀ᵐ z : I, 0 < z ∧ z < 1 := by
    filter_upwards [volume.ae_ne (0:I),volume.ae_ne (1:I)] with z hz hz'
    exact ⟨lt_of_le_of_ne z.2.1 hz.symm,lt_of_le_of_ne z.2.2 hz'⟩
  have mq : lowerCut f < m := (show (lowerCut f:ℝ) < m by
    have hh : 1-(m:ℝ) ≤ lowerCut (flipOuter f) := a.low
    linarith only [hh,h.gap])
  have mt := a.sel.orient.trans_lt mq
  filter_upwards [mi.quasiMeasurePreserving.ae reg,mj.quasiMeasurePreserving.ae reg,
    mx.quasiMeasurePreserving.ae reg,mx.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut f)),
    mx.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter f))),
    mx.quasiMeasurePreserving.ae (high_trace h.alt hr),
    mx.quasiMeasurePreserving.ae (high_trace (flipOuter_alt h.alt) hv),a.bitL,
    rot.quasiMeasurePreserving.ae a.bitR,sw.quasiMeasurePreserving.ae a.bitR,
    sw.quasiMeasurePreserving.ae a.bitL] with p hi hj hx hn hn' hur huv h₁ h₂ h₃ h₄
  rcases p with ⟨i,j,x⟩
  change 0 < i ∧ i < 1 at hi
  change 0 < j ∧ j < 1 at hj
  change 0 < x ∧ x < 1 at hx
  refine ⟨fun li lj => ⟨?_,?_,?_⟩,fun li uj => ⟨?_,?_,?_⟩,fun ui lj =>
    ⟨?_,?_,?_⟩,fun ui uj => ⟨?_,?_,?_⟩⟩
  · rcases (show x ≠ lowerCut f from hn).lt_or_gt with l|l
    · exact iff_of_false (by rw [h.low_bit li hj.1 l]; decide) l.not_gt
    exact iff_of_true (h.low_full hi.1 lj l) l
  · rcases (show x ≠ lowerCut (flipOuter f) from hn').lt_or_gt with l|l
    · exact iff_of_false (by change flipOuter f (j,i,x) ≠ true
                             rw [h.flip.low_bit lj hi.1 l]; decide) l.not_gt
    exact iff_of_true (h.flip.low_full hj.1 li l) l
  · rw [h.low_bit li hx.1 (lj.trans_le h.leL)]; decide
  · intro hb
    exact (mq.trans uj).not_ge (((threshold_of_bit h.alt hb).trans
      (threshold_le_upperTrace f i hx.2)).trans_eq (h.trace hi.1 li))
  · exact h.low_full hx.1 li (mq.trans uj)
  · exact (h₃ uj).trans (by rw [h.trace hi.1 li])
  · exact h.flip.low_full hx.1 lj (mt.trans ui)
  · intro hb
    exact (mt.trans ui).not_ge (((threshold_of_bit (flipOuter_alt h.alt)
      (show flipOuter f (j,i,x) = true from hb)).trans (threshold_le_upperTrace _ _ hx.2)).trans_eq
        (h.flip.trace hj.1 lj))
  · exact (h₄ ui).trans (by rw [h.flip.trace hj.1 lj])
  · exact (h₁ ui).trans (huv j uj hj.2)
  · exact (h₂ uj).trans (hur i ui hi.2)
  · apply (h₄ ui).mpr
    change x < upperTrace (flipOuter f) j
    rw [upper_after_cut (flipOuter_alt h.alt) (hM.trans_lt uj)]
    exact hx.2

#print axioms table
end Colouring.Continuum.FlatLow
