module

public import StrictWeightedAction

@[expose] public section


/-! W07. The double intersection contributes a constant correction. -/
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

open Hessian (W W_false W_true)
variable (d:Regime g h l)
include a b c d
lemma square_cell :
    ∀ᵐ v:Pair,v.1∈initial g l → v.2∈initial g l →
      cell g h l v = rows g l*price g-rows g l*cols g l := by
  filter_upwards [ae_before (outgoing_action a b c d),ae_after (incoming_action a b c d),
    measurePreserving_fst.quasiMeasurePreserving.ae d.levels,
    measurePreserving_snd.quasiMeasurePreserving.ae d.levels] with v hv hw hr hc hx hy
  have he : missingIn g h l v=rows g l := by
    rw [←(hr hx).2]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hv] with z hz hi
    by_cases h₁:outDeg g (z,v.1)≤l
    · rw [W_false ((hz hi hx.1 hy).mpr h₁),sub_zero,outgoingTrace,indicator_of_mem
        (show (z,v.1)∈{v|outDeg g v≤l} from h₁),Pi.one_apply]
    have he : h (z,v)=true := by_contra fun e => h₁ ((hz hi hx.1 hy).mp e)
    rw [W_true he,sub_self,outgoingTrace,indicator_of_notMem
      (show (z,v.1)∉{v|outDeg g v≤l} from h₁)]
  have hs : missingOut g h l v=cols g l := by
    rw [←(hc hy).1]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hw] with z hz hi
    by_cases h₁:inDeg g (v.2,z)≤l
    · rw [W_false ((hz hx hy.1 hi).mpr h₁),sub_zero,incomingTrace,indicator_of_mem
        (show (v.2,z)∈{v|inDeg g v≤l} from h₁),Pi.one_apply]
    have he : h (v.1,v.2,z)=true := by_contra fun e => h₁ ((hz hx hy.1 hi).mp e)
    rw [W_true he,sub_self,incomingTrace,indicator_of_notMem
      (show (v.2,z)∉{v|inDeg g v≤l} from h₁)]
  rw [cell,he,hs]

lemma square_total :
    (∫ v in initial g l ×ˢ initial g l,cell g h l v)=
      cRank g l^2*(rows g l*price g-rows g l*cols g l) := by
  trans ∫ _ in initial g l ×ˢ initial g l,rows g l*price g-rows g l*cols g l
  · refine setIntegral_congr_ae ((H_meas ..).prod (H_meas ..)) ?_
    filter_upwards [square_cell a b c d] with v hv hi
    exact hv hi.1 hi.2
  have hm : volume.real (initial g l) = cRank g l := H_mass d.phase.pos.le d.phase.size
  rw [setIntegral_const,smul_eq_mul,Measure.volume_eq_prod,measureReal_prod_prod,hm,sq]

#print axioms square_total


end Colouring.Continuum.Residual.Arms
