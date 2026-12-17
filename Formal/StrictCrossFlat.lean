module

public import StrictFlatLayer
public import StrictEqualRoot
public import StrictCrossFinal

@[expose] public section


/-! R07. With both low plateaux flat, the incoming bound 1−q holds all the way to the cut. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable (ha : area f=0)
include a ha
lemma pins : ∀ᵐ x:I, x<lowerCut g → wL g x=1-q g ∧ upperTrace g x=lowerCut g :=
  zero_area_trace a.flat.meas a.flat.alt a.flat.opt (a.area_left.trans ha)

lemma low_full : ∀ᵐ v:T, v.2.1<lowerCut g → lowerCut g<v.2.2 → g v = true := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (0:I)),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (pins a ha))]
    with v he hh hi hj
  apply left_bit a.flat.meas a.flat.alt (lt_of_le_of_ne v.1.2.1 he.symm)
  rw [(hh hi).1]
  exact sub_lt_sub_left (show q g < (v.2.2:ℝ) from hj) _

include c
lemma low_stop : ∀ᵐ v:T, v.1<lowerCut g → lowerCut g<v.2.1 → h v ≠ true := by
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (pins a ha),c.idle,
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (1:I)))]
    with v he hi hn hx hy
  rw [hi (.inl (fun h => hx.not_gt h.1))]
  intro hb
  exact hy.not_ge ((threshold_of_bit a.flat.alt hb).trans
    ((threshold_le_upperTrace _ _ (lt_of_le_of_ne v.2.2.2.2 hn)).trans_eq (he hx).2))

lemma income : ∀ᵐ v:Pair, lowerCut g<v.1 → N h v.1 v.2 ≤ 1-q g := by
  filter_upwards [ae_before (low_stop a c ha)] with v hv hi
  rw [q,← length]
  refine len_ae (show inc h v.1 v.2 ≤ᵐ[volume] Ioi (lowerCut g) from ?_)
  filter_upwards [hv,volume.ae_ne (lowerCut g)] with x hx he hb
  exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h => hx h hi hb) he.symm

lemma force : ∀ᵐ v:Pair, D h v.1 v.2<q g → ∀ᵐ x:I, lowerCut g<x → h (x,v)=true := by
  filter_upwards [c.force,measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (income a c ha))]
    with v hv hi hd
  filter_upwards [hv,hi] with x hx hx' he
  exact hx.1 (by linarith only [hx' he,hd])

#print axioms force


end Colouring.Continuum.CrossStrip
