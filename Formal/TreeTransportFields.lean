module

public import TreeTransportResponse
public import StrictWeightedSupport
public import TreeWeightedBridge
public import SharpSupportParent

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian WeightedLayer
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

lemma oneEq {p : I} (h : ((p:ℝ)=1 ↔ inDeg g (l,r) ≤ m)) :
    ({v:I | (v:ℝ)=1}.indicator (1:I→ℝ) p)=incomingTrace g m (l,r) := by
  simp only [indicator,mem_ofPred_eq,h,Pi.one_apply,incomingTrace]

lemma in_slice {k:Rule} {A:I→ℝ} {x:I} (hk:Measurable k) (hq:lowerCut g<σ l)
    (hb:Bounded A) (he:∀ᵐ y:I,A (ι g l y)=Action.one (WeightedLayer.selected k) (x,y)) :
    (∫ i in J g l,A i)=Strip.L g l*Action.row (WeightedLayer.selected k) x := by
  rw [ι_integral hq hb,integral_congr_ae he]
  congr 1
  change (∫ y,{y|(x,y)∈WeightedLayer.selected k}.indicator (1:I→ℝ) y)=_
  erw [integral_indicator_one ((selected_meas hk).preimage (measurable_const.prodMk measurable_id))]
  rfl

include a b c d
theorem rows :
    ∀ᵐ x:I,P₀ g l (ι g l x)=Strip.L g l*Action.row (WeightedLayer.selected (residual g l)) x ∧
      kLength g l (ι g l x)=Strip.L g l*Action.row (WeightedLayer.selected (flipOuter (residual g l))) x ∧
      (∫ i in J g l,incomingTrace g l (i,ι g l x))=Strip.L g l*Action.col (WeightedLayer.selected (residual g l)) x := by
  have hq := (child_gap a c.blocks).1
  have hk := residual_meas hq a.flat.meas
  filter_upwards [ae_fwd (scaled_in a b c d),ae_rev (scaled_out a b c d),
    ae_rev (scaled_in a b c d)] with x hw ho hi
  refine ⟨in_slice hk hq ((incoming_bd a.flat.meas l).comp
    (measurable_const.prodMk measurable_id)) ?_,in_slice (flipOuter_meas hk) hq
      ((outgoing_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const)) ?_,?_⟩
  · filter_upwards [hw] with y he
    exact (oneEq (l:=ι g l x) (r:=ι g l y) he.2).symm
  · filter_upwards [ho] with y he
    change outgoingTrace g l (ι g l y,ι g l x)=
      {z:I|(z:ℝ)=1}.indicator (1:I→ℝ) (outDeg (residual g l) (y,x))
    have hu : (outDeg (residual g l) (y,x):ℝ)=1 ↔ outDeg g (ι g l y,ι g l x)≤l := he.2
    simp only [outgoingTrace,indicator,mem_ofPred_eq,hu,Pi.one_apply]
  erw [ι_integral hq ((incoming_bd a.flat.meas l).comp (measurable_id.prodMk measurable_const))]
  congr 1
  change _ = volume.real {y | (y,x)∈WeightedLayer.selected (residual g l)}
  erw [←integral_indicator_one ((selected_meas hk).preimage (measurable_id.prodMk measurable_const))]
  apply integral_congr_ae
  filter_upwards [hi] with y he
  exact (oneEq (l:=ι g l y) (r:=ι g l x) he.2).symm

theorem areas :
    U g l=Strip.L g l^2*volume.real (WeightedLayer.selected (residual g l)) ∧
    V g l=Strip.L g l^2*volume.real (WeightedLayer.selected (flipOuter (residual g l))) := by
  have hq := (child_gap a c.blocks).1
  have hk := residual_meas hq a.flat.meas
  constructor
  · rw [←U_area a b c d,area_indicator _ (measurableSet_le (inDeg_meas a.flat.meas) measurable_const)]
    change (∫ v in J g l ×ˢ J g l,incomingTrace g l v)=_
    rw [ι_integral₂ hq (incoming_bd a.flat.meas l),←integral_indicator_one (selected_meas hk)]
    congr 1
    apply integral_congr_ae
    filter_upwards [scaled_in a b c d] with v he
    exact (oneEq (l:=(ι₂ g l v).1) (r:=(ι₂ g l v).2) he.2).symm
  rw [←V_area a b c d,area_indicator _ (measurableSet_le (outDeg_meas a.flat.meas) measurable_const)]
  change (∫ v in J g l ×ˢ J g l,outgoingTrace g l v)=_
  have hm := selected_meas (flipOuter_meas hk)
  rw [ι_integral₂ hq (outgoing_bd a.flat.meas l),←integral_indicator_one hm]
  congr 1
  have hu : (∫ v:Pair,Action.one (WeightedLayer.selected (flipOuter (residual g l))) v.swap)=
      ∫ v:Pair,Action.one (WeightedLayer.selected (flipOuter (residual g l))) v := by
    have mp:MeasurePreserving (Prod.swap:Pair→Pair) volume volume := Measure.measurePreserving_swap
    conv => rhs;rw [←mp.map_eq,integral_map mp.aemeasurable (Action.one_meas hm).aestronglyMeasurable]
  refine Eq.trans ?_ hu
  apply integral_congr_ae
  filter_upwards [scaled_out a b c d] with v he
  change outgoingTrace g l (ι₂ g l v)=
    {z:I|(z:ℝ)=1}.indicator (1:I→ℝ) (outDeg (residual g l) v)
  simp only [outgoingTrace,indicator,mem_ofPred_eq,he.2,Pi.one_apply]

omit b d in
theorem bits_map : ∀ᵐ v:Colouring.Continuum.T,
    1-bits h (ι₃ g l v)=bits (residual g l) v := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem₃ hq,ι_ae₃ hq c.blocks.residual] with v hv hh
  rw [residual_bit]
  simp only [bits,event,indicator,mem_ofPred_eq,hh hv.1.2 hv.2.1.2 hv.2.2.2]
  by_cases he:g (ι₃ g l v)=true <;> simp [he]

omit b d in
theorem raw_mass : rawMass g h l=Strip.L g l^3*Tree.M (event (residual g l)) := by
  have hq := (child_gap a c.blocks).1
  rw [rawMass,ι_integral₃ hq (paid_bd c.blocks.meas),integral_congr_ae (bits_map a c)]
  rw [bits,integral_indicator_one (event_meas (residual_meas hq a.flat.meas))]
  rfl

#print axioms areas
#print axioms rows
#print axioms raw_mass
end Colouring.Continuum.Residual.Arms.Swap
