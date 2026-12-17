module

public import TreeLiftLine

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

variable {u:Rule}
include a b c
theorem prices (d:Law g l w v) (hu:Measurable u) (hk:Measurable k)
    (he : ∀ x:T,x∉cube g l → bits h x=bits u x)
    (hm:∀ᵐ x:T,1-bits u (ι₃ g l x)=bits k x) :
    ∀ᵐ x:Pair,Split.inc u w (ι₂ g l x)=1-q g+Strip.L g l*((∫ z,v z)-1)-Strip.L g l*Split.inc k v x ∧
    ((inDeg (residual g l) x:ℝ)≠1 →
    Split.out u w (ι₂ g l x)=1-q g+Strip.L g l*((∫ z,v z)-1)-Strip.L g l*Split.out k v x) := by
  have hq := (child_gap a c.blocks).1
  have hh := c.blocks.meas
  have hf := residual_meas hq a.flat.meas
  have hb:=bits_map a c
  have hp:=Pins.outer a b c
  filter_upwards [ι_mem₂ hq,ι_ae₂ hq (ae_before hp),ι_ae₂ hq (ae_after hp),
    rates a b c (regime a b c),ae_before hm,ae_after hm,ae_before hb,ae_after hb]
    with p hv hl hr hx hm hn hi ho
  constructor
  · apply line hq d (pins_in hh (ι₂ g l p)) (pins_in hu (ι₂ g l p))
      (pins_in hf p) (pins_in hk p) (fun z hz => he _ (fun h=>hz h.1)) _ hi hm
    · erw [Collapse.int_in hh,Collapse.int_in hf]
      exact hx.prior
    filter_upwards [hl] with z h' hz
    rw [←bit_as,bit,ite_eq_right (h'.stop (hz.trans_le a.term.sel.orient) hv.1.1)]
  intro h₁
  apply line hq d (pins_out hh (ι₂ g l p)) (pins_out hu (ι₂ g l p))
    (pins_out hf p) (pins_out hk p) (fun z hz=>he _ (fun h=>hz h.2.2)) _ ho hn
  · erw [Collapse.int_out hh,Collapse.int_out hf]
    exact hx.exact h₁
  filter_upwards [hr] with z h' hz
  rw [←bit_as,bit,ite_eq_right (h'.last (a.term.sel.orient.trans_lt hv.2.1) hz)]

theorem prices_old (d:Law g l w v) :
    ∀ᵐ x:Pair,Split.inc h w (ι₂ g l x)=1-q g+Strip.L g l*((∫ z,v z)-1)-
      Strip.L g l*Split.inc (residual g l) v x :=
  (prices a b c d c.blocks.meas (residual_meas (child_gap a c.blocks).1 a.flat.meas)
    (fun _ _=>rfl) (bits_map a c)).mono fun _ h=>h.1

theorem prices_new (d:Law g l w v) (hk:Measurable k) :
    ∀ᵐ x:Pair,Split.inc (patch g h l k) w (ι₂ g l x)=1-q g+
      Strip.L g l*((∫ z,v z)-1)-Strip.L g l*Split.inc k v x ∧
    ((inDeg (residual g l) x:ℝ)≠1 → Split.out (patch g h l k) w (ι₂ g l x)=1-q g+
      Strip.L g l*((∫ z,v z)-1)-Strip.L g l*Split.out k v x) :=
  prices a b c d (measurable c.blocks.meas hk g l) hk (same_outside g h l k)
    (patch_map (child_gap a c.blocks).1 k)

#print axioms prices_new

end Colouring.Continuum.Residual.Arms.Swap.Lifting
