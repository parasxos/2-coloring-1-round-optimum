module

public import TreeLiftPrices

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap.Lifting
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

include a b c
theorem pullback (d:Law g l w v) (hk:Measurable k) (hg:Guard (residual g l) k)
    (ht:Strip.L g l*τ=2*(1-q g+Strip.L g l*((∫ z,v z)-1))-(∫ z,w z)) :
    ∀ᵐ x:T,diff h (patch g h l k) w (∫ z,w z) (ι₃ g l x)=
      Strip.L g l*diff (residual g l) k v τ x := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [bits_map a c,patch_map (h:=h) hq k,Residual.Arms.at_first (prices_old a b c d),
    measurePreserving_snd.quasiMeasurePreserving.ae (prices_new a b c d hk),
    hg,pair_bits (residual_meas hq a.flat.meas),
    measurePreserving_fst.quasiMeasurePreserving.ae d.pull,
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae d.pull),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae d.pull)]
    with x h₀ h₁ h₂ h₃ h₄ h₅ hx hy hz
  have he:Split.mass₃ w (ι₃ g l x)=Split.mass₃ v x := by
    change w (ι g l x.1)*(w (ι g l x.2.1)*w (ι g l x.2.2))=_
    rw [hx,hy,hz];rfl
  by_cases hn:(inDeg (residual g l) x.2:ℝ)=1
  · have hb : bits k x=bits (residual g l) x := by rw [←bit_as,←bit_as,h₄ (.inl hn),h₅.1 hn]
    have hc : bits (patch g h l k) (ι₃ g l x)=bits h (ι₃ g l x) := sub_right_inj.mp
      (h₁.symm ▸ (h₀.symm ▸ hb) : 1-bits (patch g h l k) (ι₃ g l x)=1-bits h (ι₃ g l x))
    rw [diff,diff,hb,hc,sub_self,sub_self,mul_zero,mul_zero,zero_mul,zero_mul,mul_zero]
  have hw : (∫ z,w z)-Split.inc h w (ι₂ g l (x.1,x.2.1))-Split.out (patch g h l k) w (ι₂ g l x.2)=
      - Strip.L g l*(τ-Split.inc (residual g l) v (x.1,x.2.1)-Split.out k v x.2) := by
    rw [h₂,h₃.2 hn]
    linarith only [ht]
  unfold diff
  rw [he,←h₀,←h₁]
  erw [hw]
  ring

theorem trial (d:Law g l w v) (hk:Measurable k) (hg:Guard (residual g l) k)
    (ht:Strip.L g l*τ=2*(1-q g+Strip.L g l*((∫ z,v z)-1))-(∫ z,w z)) :
    Split.value (patch g h l k) w-Split.value h w =
      Strip.L g l^4*(score k τ v-score (residual g l) τ v) := by
  have hq := (child_gap a c.blocks).1
  have hh:=c.blocks.meas
  have hu:=measurable hh hk g l
  let G:=diff h (patch g h l k) w (∫ z,w z)
  have he : G=(cube g l).indicator G := by
    funext x
    by_cases h': x∈cube g l
    · rw [indicator_of_mem h']
    rw [indicator_of_notMem h']
    simp only [G,diff,←same_outside g h l k x h',sub_self,mul_zero,zero_mul]
  rw [Split.int_val hh hu d.outer,score_diff (residual_meas hq a.flat.meas) hk d.inner]
  change (∫ p,G p)=_
  erw [he,integral_indicator (measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)),
    ι_integral₃ hq (bounded_diff hh hu d.outer _),integral_congr_ae (pullback a b c d hk hg ht),
    integral_const_mul]
  ring

theorem plain (hr:Strip.L g l*(r:ℝ)=cRank g l) (hk:Measurable k) (hg:Guard (residual g l) k) :
    Split.value (patch g h l k) 1-Split.value h 1 = Strip.L g l^4*
      (WeightedLayer.value k r-WeightedLayer.value (residual g l) r) := by
  have hq := (child_gap a c.blocks).1
  rw [←score_plain hk,←score_plain (residual_meas hq a.flat.meas)]
  refine trial a b c (law_one _ _) hk hg ?_
  simp only [Pi.one_apply,integral_const,probReal_univ,one_smul,sub_self,mul_zero,add_zero]
  linarith only [Swap.charge hr]

#print axioms plain

end Colouring.Continuum.Residual.Arms.Swap.Lifting
