module

public import TreeTransportCuts
public import StrictWeightedLimits

@[expose] public section


/-! W09. The actual middle band excludes incoming ties at the normalized price. -/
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

variable (d:Regime g h l)
include a b c
theorem block_neq : ∀ᵐ v:T,v.1∈J g l → v.2.2∈Strip.band g →
    N h v.1 v.2.1+D h v.2.1 v.2.2≠1 := by
  have hh := c.blocks.meas
  filter_upwards [at_first (ae_before (Pins.outer a b c)),measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_after (Pins.outer a b c)),tie_identity hh (Split.best hh c.blocks.opt)]
    with v hv ho he hx hz ht
  obtain ⟨z,_,hz',hp,hq,hr⟩ := regular_between (show 0≤(0:ℝ) from le_rfl) (tpos a.term.sel)
    (small g).2.2 (hv.and (ho.and (he ht)))
  have h₁ : prior h v z ≠ true := hp.stop (show z<lowerCut g from
    (show z<small g from hz').trans_le a.term.sel.orient) hx.1
  have h₂ : after h v z ≠ true := hq.last hz.1 hz'
  norm_num [bit,h₁,h₂] at hr

include d
theorem no_price : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l → N h v.1 v.2≠q g := by
  filter_upwards [border_costs a b c d.phase.left d.phase.right,ae_after (block_neq a b c),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (Swap.band_degrees a b c d))]
    with v hv he hw hx hy
  by_cases hh:v.2∈leftSet g l
  · exact ((hv hx hy).1 hh).ne'
  obtain ⟨z,hz,hz',hn,hd⟩ := choose_rank (show small g<lowerCut g from show t g<q g from sub_pos.mp (d_pos a c)) (he.and hw)
  have hz₀ : z∈Strip.band g := ⟨hz,hz'⟩
  have ht := (hd hz₀).1 hy
  rw [Swap.bandBit,indicator_of_notMem hh,mul_zero,add_zero] at ht
  intro h'
  apply hn hx hz₀
  change N h v.1 v.2+D h v.2 z=1
  linarith only [h',ht]

theorem no_incoming_price (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    ∀ᵐ v:Pair,(inDeg (residual g l) v:ℝ)≠1-(r:ℝ) := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem₂ hq,ι_ae₂ hq (no_price a b c d),scaled_in a b c d,
    ι_ae₂ hq (Swap.inner_degrees a b c d)] with v hv he hi hs hh
  apply he hv.1 hv.2
  rw [(hs hv.1 hv.2).1,← hi.1,hh,Swap.charge hr]
  ring

#print axioms no_incoming_price


end Colouring.Continuum.Residual.Arms
