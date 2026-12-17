module

public import TreeStepEndSum
public import SharpChildTransfer
public import TreeWeightedPairTrial

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

variable (hq:lowerCut g<σ l) (hr:Strip.L g l*(r:ℝ)=cRank g l)
include hq hr

lemma retained : ∀ᵐ x:I,ι g l x∈smaller g l ↔ r<x := by
  filter_upwards [ι_mem hq,volume.ae_ne r] with x hx he
  change _ ∧ ι g l x∉H g l (cRank g l) ↔ _
  rw [and_iff_right hx,ι_H hq hr hx]
  exact ⟨fun h=>lt_of_le_of_ne (le_of_not_gt h) he.symm,fun h=>h.not_gt⟩

lemma on_retained {F:I→ℝ} (hf:Bounded F) :
    (∫ x in smaller g l,F x)=Strip.L g l*(∫ z in Ioi r,F (ι g l z)) := by
  have hs:=smaller_meas g l
  have he: (∫ x in J g l,(smaller g l).indicator F x)=∫ x in smaller g l,F x := by
    rw [integral_indicator hs,Measure.restrict_restrict hs,inter_eq_self_of_subset_left (smaller_in ..)]
  rw [←he,ι_integral hq (hf.indicator hs),←integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [retained hq hr] with x hx
  simp [indicator,hx]

lemma on_retained₂ {F:Pair→ℝ} (hf:Bounded F) :
    (∫ x in smaller g l ×ˢ smaller g l,F x)=Strip.L g l^2*(∫ z in Ioi r ×ˢ Ioi r,F (ι₂ g l z)) := by
  have hs:=(smaller_meas g l).prod (smaller_meas g l)
  have he: (∫ x in J g l ×ˢ J g l,(smaller g l ×ˢ smaller g l).indicator F x)=
      ∫ x in smaller g l ×ˢ smaller g l,F x := by
    rw [integral_indicator hs,Measure.restrict_restrict hs,
      inter_eq_self_of_subset_left (show smaller g l ×ˢ smaller g l ⊆ J g l ×ˢ J g l
        from fun _ h=>⟨h.1.1,h.2.1⟩)]
  rw [←he,ι_integral₂ hq (hf.indicator hs),←integral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
  congr 1
  apply integral_congr_ae
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (retained hq hr),
    measurePreserving_snd.quasiMeasurePreserving.ae (retained hq hr)] with x hx hy
  simp [indicator,ι₂,hx,hy]

omit hq in
include a c in
theorem retained_price :
    md g h l=dil g l^4*Step.priceAt (residual g l) (Ioi r) (1-(r:ℝ)) := by
  have hq:=(child_gap a c.blocks).1
  have he:=bits_map a c
  have hf:=Step.rev_meas c.blocks.meas
  have hl:price g=Strip.L g l*(1-(r:ℝ)):=by
    rw [mul_sub,mul_one,hr,height_id,cRank,price];ring
  have hh:∀ᵐ z:Pair,Step.box (Step.rev h) (smaller g l) (price g) (ι₂ g l z)=
      Strip.L g l^2*Step.box (residual g l) (Ioi r) (1-(r:ℝ)) z := by
    filter_upwards [ae_before he,ae_after he] with z h₁ h₂
    have hu:Mark.prev (Step.rev h) (smaller g l) (ι₂ g l z)=
        Strip.L g l*Mark.prev (residual g l) (Ioi r) z := by
      unfold Mark.prev
      have hb : Bounded (fun x:I=>Hessian.W (Step.rev h) x (ι₂ g l z).1 (ι₂ g l z).2) :=
        (bbits hf).comp (measurable_id.prodMk measurable_const)
      rw [on_retained hq hr hb]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae h₁] with x hx
      rw [Hessian.W,Step.rev_bit];exact hx
    have hv:Mark.nextW (Step.rev h) (smaller g l) (ι₂ g l z)=
        Strip.L g l*Mark.nextW (residual g l) (Ioi r) z := by
      unfold Mark.nextW
      have hb : Bounded (fun x:I=>Hessian.W (Step.rev h) (ι₂ g l z).1 (ι₂ g l z).2 x) :=
        (bbits hf).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [on_retained hq hr hb]
      congr 1
      apply integral_congr_ae
      filter_upwards [ae_restrict_of_ae h₂] with x hx
      rw [Hessian.W,Step.rev_bit];exact hx
    rw [Step.box,hu,hv,hl,Step.box];ring
  rw [md,←Step.rev_price c.blocks.meas (smaller_meas ..),Step.priceAt,
    on_retained₂ hq hr (Step.box_bd hf (smaller_meas ..) _),
    integral_congr_ae (ae_restrict_of_ae hh),integral_const_mul,Step.priceAt,dil,div_pow]
  ring

#print axioms retained_price

end Colouring.Continuum.Residual.Arms.Swap

