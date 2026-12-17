module

public import StrictWeightedDegrees
public import TreeWeightedPins

@[expose] public section


/-! W07. The initial portion of the normalized interval realizes both hinges. -/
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
lemma ι_H {z:ℝ} (hq:lowerCut g<σ l) (hr:Strip.L g l*(r:ℝ)=z) (hx:ι g l x∈J g l) :
    ι g l x∈H g l z ↔ x<r := by
  change _ ∧ (σ l:ℝ)-z < (ι g l x:ℝ) ↔ _
  rw [and_iff_right hx,ι_val hq,←hr,sub_lt_sub_iff_left]
  exact mul_lt_mul_iff_right₀ (show 0<Strip.L g l from sub_pos.mpr hq)

include a b c d
lemma residual_pins (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    WeightedLayer.Pinned (residual g l) r ∧ WeightedLayer.Pinned (flipOuter (residual g l)) r := by
  have hq := (child_gap a c.blocks).1
  have hbit : ∀ᵐ v:T,residual g l v=true → h (ι₃ g l v)≠true := by
    filter_upwards [ι_mem₃ hq,ι_ae₃ hq c.blocks.residual] with v hv hh
    rw [hh hv.1.2 hv.2.1.2 hv.2.2.2]
    cases he:g (ι₃ g l v) <;> simp [residual,he]
  constructor
  · filter_upwards [ι_mem₃ hq,hbit,ι_ae₃ hq (incoming_action a b c d),
      measurePreserving_snd.quasiMeasurePreserving.ae (scaled_in a b c d)]
      with v hv hb hw hi hx he
    exact hi.2.mpr ((hw ((ι_H hq hr hv.1).mpr hx) hv.2.1 hv.2.2).mp (hb he))
  suffices hh : ∀ᵐ v:T,v.2.2<r → residual g l v=true → (outDeg (residual g l) (v.1,v.2.1):ℝ)=1 by
    exact reverse_outer.quasiMeasurePreserving.ae hh
  filter_upwards [ι_mem₃ hq,hbit,ι_ae₃ hq (outgoing_action a b c d),
    at_first (scaled_out a b c d)] with v hv hb hw hi hx he
  exact hi.2.mpr ((hw hv.1 hv.2.1 ((ι_H hq hr hv.2.2).mpr hx)).mp (hb he))

#print axioms residual_pins


end Colouring.Continuum.Residual.Arms
