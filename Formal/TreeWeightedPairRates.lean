module

public import TreeWeightedPairCost
public import StrictCornerPrice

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

open PairStep
variable {U V S : Set I}


structure Rates (g h:Rule) (l:I) (p:Pair) : Prop where
  prior : N h (ι g l p.1) (ι g l p.2)=1-q g-Strip.L g l*(inDeg (residual g l) p:ℝ)
  after : 1-q g-Strip.L g l*(outDeg (residual g l) p:ℝ)≤D h (ι g l p.1) (ι g l p.2)
  exact : (inDeg (residual g l) p:ℝ)≠1 →
    D h (ι g l p.1) (ι g l p.2)=1-q g-Strip.L g l*(outDeg (residual g l) p:ℝ)
  active : (inDeg (residual g l) p:ℝ)=1 → p.1<lowerCut (residual g l) ∧ lowerCut (residual g l)≤p.2

include a b c d
theorem rates : ∀ᵐ p:Pair, Rates g h l p := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem₂ hq,ι_ae₂ hq (inner_degrees a b c d),scaled_in a b c d,scaled_out a b c d,
    ι_ae₂ hq (in_region a b c d),ι_ae₂ hq (A_mass a b c d)] with v hv hw hi ho hh hx
  obtain ⟨hl,hr⟩ := hw hv.1 hv.2
  refine ⟨by rw [hi.1];exact hl,?_,?_,?_⟩
  · rw [ho.1]
    exact (le_add_of_nonneg_right (Mark.outX_bounds g c.blocks.meas a.term.sel _).1).trans_eq hr.symm
  · intro hn
    have hu := hx hv.1 hv.2
    rw [incomingTrace,indicator_of_notMem (show ι₂ g l v∉{v |inDeg g v≤l} from mt hi.2.mpr hn),mul_zero] at hu
    rw [ho.1]
    rwa [hu,add_zero] at hr
  intro hn
  have hm := hh hv.1 hv.2 (hi.2.mp hn)
  have he := (cuts a b c d).1
  exact ⟨(ι_H (r:=lowerCut (residual g l)) hq he hv.1).mp hm.1,
    le_of_not_gt (mt (ι_H (r:=lowerCut (residual g l)) hq he hv.2).mpr hm.2)⟩

theorem paid_band : ∀ᵐ p:Pair, lowerCut (residual g l)<p.2 →
    (inDeg (residual g l) p:ℝ)≠1 →
    ∀ᵐ z:I, z∈Strip.band g → z∉J g l ∧ h (ι g l p.1,ι g l p.2,z)≠true ∧
      1-incident h (ι g l p.1,ι g l p.2,z)=q g-N h (ι g l p.1) (ι g l p.2) := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem₂ hq,ι_ae₂ hq (ae_after (A a b c d)),scaled_in a b c d,
    measurePreserving_snd.quasiMeasurePreserving.ae (ι_ae hq (ae_fwd (band_degrees a b c d)))]
    with v hv hw hi ho ht hn
  have he := (cuts a b c d).1
  have hm := mt (ι_H (r:=lowerCut (residual g l)) hq he hv.2).mp ht.not_gt
  filter_upwards [hw,ho] with z hz h' h₀
  refine ⟨fun h => h.1.not_gt h₀.2,mt (hz hv.1 hv.2 h₀).mp (mt hi.2.mpr hn),?_⟩
  have hu := (h' h₀).1 hv.2
  rw [bandBit,indicator_of_notMem hm,mul_zero,add_zero] at hu
  change 1-(N h _ _+D h (ι g l v.2) z)=_
  rw [hu]
  ring

#print axioms rates
#print axioms paid_band
end Colouring.Continuum.Residual.Arms.Swap
