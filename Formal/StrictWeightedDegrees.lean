module

public import StrictWeightedRule
public import TreeSwapRegions

@[expose] public section


/-! W07. Full sections of the normalized residual correspond exactly to the parent hinge sets. -/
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
lemma full_degrees {x u:ℝ} {P:Prop} (hq:lowerCut g<σ l)
    (hp:0<cRank g l) (hu:u=1-q g-Strip.L g l*x)
    (hh:(u=l ∧ P) ∨ (q g≤u ∧ ¬P)) : x=1 ↔ P := by
  have he : x=1 ↔ u=l := by
    have hl : 0<Strip.L g l := sub_pos.mpr hq
    have hb : Strip.L g l=1-(l:ℝ)-q g := by rw [Strip.L,unitInterval.coe_symm_eq]
    constructor
    · intro h
      rw [h,mul_one] at hu
      linarith only [hu,hb]
    intro h
    apply mul_left_cancel₀ hl.ne'
    linarith only [hu,hb,h]
  rw [cRank,Mark.height_gap] at hp
  rcases hh with hh|hh
  · exact iff_of_true (he.mpr hh.1) hh.2
  exact iff_of_false (fun h => (sub_pos.mp hp).not_ge ((he.mp h) ▸ hh.1)) hh.2

include a b c d
theorem scaled_in :
    ∀ᵐ v:Pair, Strip.L g l*(inDeg (residual g l) v:ℝ)=missingIn g h l (ι₂ g l v) ∧
      ((inDeg (residual g l) v:ℝ)=1 ↔ inDeg g (ι₂ g l v)≤l) := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem₂ hq,ι_ae₂ hq (Swap.inner_degrees a b c d),ι_ae₂ hq (pair_data a b c),
    ι_ae₂ hq (hinge_in a b c d)] with v hv hd hw hh
  have he := (hd hv.1 hv.2).1
  have hm := (hw hv.1 hv.2).inc_eq
  have hl := residual_prior hq a.flat.meas v
  constructor
  · rw [hl]
    exact sub_right_inj.mp (hm.symm.trans he)
  exact full_degrees hq d.phase.pos (by rw [hl];exact hm) (hh hv.1 hv.2)

theorem scaled_out :
    ∀ᵐ v:Pair, Strip.L g l*(outDeg (residual g l) v:ℝ)=missingOut g h l (ι₂ g l v) ∧
      ((outDeg (residual g l) v:ℝ)=1 ↔ outDeg g (ι₂ g l v)≤l) := by
  have hq := (child_gap a c.blocks).1
  filter_upwards [ι_mem₂ hq,ι_ae₂ hq (Swap.inner_degrees a b c d),
    ι_ae₂ hq (ae_after c.blocks.residual),ι_ae₂ hq (hinge_out a b c d)] with v hv hd hw hh
  have he : Strip.L g l*(outDeg (residual g l) v:ℝ)=missingOut g h l (ι₂ g l v) := by
    rw [residual_after hq a.flat.meas]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    filter_upwards [hw] with z hz h'
    change 1-bits g ((ι₂ g l v).1,(ι₂ g l v).2,z)=1-bits h ((ι₂ g l v).1,(ι₂ g l v).2,z)
    simp only [bits,event,indicator,mem_setOf_eq,hz hv.1.2 hv.2.2 h'.2]
  refine ⟨he, full_degrees hq d.phase.pos ?_ (hh hv.1 hv.2)⟩
  rw [he,(hd hv.1 hv.2).2,add_sub_cancel_right]

#print axioms scaled_in
#print axioms scaled_out


end Colouring.Continuum.Residual.Arms
