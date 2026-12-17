module

public import TreeLiftTrial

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

variable (hr:Strip.L g l*(r:ℝ)=cRank g l) (hk:Measurable k) (hg:Guard (residual g l) k)
  (he:WeightedLayer.value k r=WeightedLayer.value (residual g l) r)
include a b c hr hk hg

theorem maximal :
    WeightedLayer.value k r ≤ WeightedLayer.value (residual g l) r := by
  have hh:=c.blocks.meas
  have h₀:=Split.val_max hh c.blocks.opt (measurable hh hk g l)
  have hp:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  have hv:=plain a b c hr hk hg
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ((hv.symm).trans_le (sub_nonpos.mpr h₀)) (pow_pos hp 4))

include he
theorem tied : Split.value (patch g h l k) 1=Split.value h 1 := by
  have h₀:=plain a b c hr hk hg
  rw [he,sub_self,mul_zero] at h₀
  exact sub_eq_zero.mp h₀

theorem optimal : Optimal 0 (patch g h l k) := by
  have hh:=c.blocks.meas
  have hu:=measurable hh hk g l
  have h₀:=tied a b c hr hk hg he
  rw [Split.plain hh,Split.plain hu] at h₀
  intro F hF
  have hx:=c.blocks.opt F hF
  change Colouring.Continuum.mean (patch g h l k)-Tree.J (event (patch g h l k))=Colouring.Continuum.mean h-Tree.J (event h) at h₀
  simp only [point,tilt,agreement_event hh,agreement_event hu] at hx ⊢
  linarith only [hx,h₀]

theorem strict_j :
    let u:=patch g h l k
    ∀ᵐ v:T,v.1∈J g l → v.2.2∈J g l →
      (u v=true ↔ incident u v<1) ∧ incident u v≠1 := by
  let u:=patch g h l k
  have hh:=measurable c.blocks.meas hk g l
  have ho:=optimal a b c hr hk hg he
  filter_upwards [at_first (ae_before (Pins.outer a b c)),measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_after (Pins.outer a b c)),tie_identity hh (Split.best hh ho),weak_bit hh ho] with v hv ho he hw hx hz
  have hu : incident u v≠1 := by
    intro ht
    obtain ⟨z,_,hz',hp,hq,hr⟩ := regular_between (show 0≤(0:ℝ) from le_rfl) (tpos a.term.sel)
      (small g).2.2 (hv.and (ho.and (he ht)))
    have hh := (show z<small g from hz').trans_le a.term.sel.orient
    have hn:z∉J g l:=fun h=>hh.not_gt h.1
    have h₁ : prior u v z ≠ true := by
      change patch _ _ _ _ (z,v.1,v.2.1)≠true
      rw [patch,ite_eq_right (show (z,v.1,v.2.1)∉cube g l from fun h=>hn h.1)]
      exact hp.stop hh hx.1
    have h₂ : Colouring.Continuum.after u v z ≠ true := by
      change patch _ _ _ _ (v.2.1,v.2.2,z)≠true
      rw [patch,ite_eq_right (show (v.2.1,v.2.2,z)∉cube g l from fun h=>hn h.2.2)]
      exact hq.last (a.term.sel.orient.trans_lt hz.1) hz'
    change bit (prior u v z)+bit (Colouring.Continuum.after u v z)=1 at hr
    norm_num [bit,h₁,h₂] at hr
  exact ⟨⟨fun h=>lt_of_le_of_ne (hw.1 h) hu, fun h=>by_contra fun e=>h.not_ge (hw.2 e)⟩,hu⟩

#print axioms strict_j

end Colouring.Continuum.Residual.Arms.Swap.Lifting
