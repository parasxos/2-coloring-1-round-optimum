module

public import TreeSplitMark
public import TreeStripExtension

@[expose] public section


/-! A09. Local hypotheses for a split in original coordinates.
Only the sections touching the block and the unchanged exterior
decisions are specified. The rule need not be monotone elsewhere. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip.Split
open ZPlateau Colouring.Tree
open Collapse (Bounded bbits)

variable {f g h k : Rule} {e X s m l β r d : I} {w : I → ℝ} {Y Z : Set I}

structure Block (g h : Rule) (r d : I) : Prop where
  meas : Measurable h
  left : ∀ᵐ v : T, lowerCut g < v.1 → v.2.1 ∈ Ioo (lowerCut g) r → v.2.2 ∈ Ioo d r → h v = true
  right : ∀ᵐ v : T, v.1 ∈ Ioo d r → v.2.1 ∈ Ioo (lowerCut (flipOuter g)) d →
    lowerCut (flipOuter g) < v.2.2 → h v = true
  full : ∀ᵐ v : T, v.1 ∈ Ioo d r → v.2.1 ∈ Ioo d r → (h v = true ↔ d < v.2.2)
  idle : ∀ᵐ v : T, v.1 < lowerCut g ∨ v.2.2 < lowerCut (flipOuter g) → h v = g v

def cut (g h : Rule) (r : I) (Y Z : Set I) := ResetData.rule h Y Z r (lowerCut (flipOuter g))

structure Division (Y Z : Set I) (r d : I) : Prop where
  my : MeasurableSet Y
  mz : MeasurableSet Z
  left : Y ⊆ Ioo d r
  right : Z ⊆ Ioo d r
  sep : Disjoint Y Z

lemma Division.cut_meas (b : Division Y Z r d) (g : Rule) (hh : Measurable h) :
    Measurable (cut g h r Y Z) := by
  rw [cut,ResetData.rule,← ResetData.decide_all,← ResetData.decide_add]
  exact PairStep.patch_meas (b.my.prod b.mz) hh (ResetData.all_meas _) (ResetData.add_meas _)

lemma exterior (a : FlatLow g s) (hd : σ s ≤ d) :
    ∀ᵐ v : T, v.1 < lowerCut g → d < v.2.2 → (g v = true ↔ v.2.1 < upperTrace g v.1) := by
  have hs := zero_saturates a.meas a.alt a.opt
  have rot : MeasurePreserving (fun p : T => (p.2.2,p.1,p.2.1)) volume volume :=
    Measure.measurePreserving_swap.comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)
  have mp : MeasurePreserving (fun v:T => (σ v.2.2,v.1)) volume volume :=
    (unitInterval.measurePreserving_symm.prod (MeasurePreserving.id volume)).comp
      (measurePreserving_fst.comp (volume_preserving_prodAssoc.symm.comp rot))
  have hm : MeasurableSet {v : T | v.2.1 ≠ upperTrace g v.1} :=
    (measurableSet_eq_fun measurable_snd.fst ((upperTrace_mono a.alt).measurable.comp
      measurable_fst)).compl
  have he : ∀ᵐ v : T, v.2.1 ≠ upperTrace g v.1 := by
    rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae hm]
    exact Eventually.of_forall fun x => measurePreserving_fst.quasiMeasurePreserving.ae
      (volume.ae_ne (upperTrace g x))
  filter_upwards [mp.quasiMeasurePreserving.ae hs,he] with v hv hn hx hz
  have h₁ : σ v.2.2 < s := unitInterval.symm_lt_comm.mp (hd.trans_lt hz)
  have hk : threshold g (v.1,v.2.2) = upperTrace g v.1 := by
    simpa using hv (a.low_zero h₁ hx)
  exact ⟨fun hb => lt_of_le_of_ne ((threshold_of_bit a.alt hb).trans_eq hk) hn,
    fun hr => bit_of_lt a.alt (hr.trans_eq hk.symm)⟩

lemma high_tail (a : Endpoint f g e X s m) (hd : σ (firstLow f) ≤ d)
    {x : I} (hx : d < x) : tail g w x = 0 := by
  have he := (unitInterval.symm_le_symm.mpr a.firstLow_term.leR).trans (hd.trans hx.le)
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z hz
  exact indicator_of_notMem (show x ∉ Iio (upperTrace g z) from
    (le_trans (show upperTrace g z ≤ σ (lowerCut (flipOuter g)) from a.flat.cap z hz) he).not_gt) _

#print axioms exterior
end Colouring.Continuum.Strip.Split
