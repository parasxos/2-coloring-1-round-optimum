module

public import TreeLiftParent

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

lemma inc_one (hh:Measurable h) (p:Pair) : Split.inc h 1 p=(inDeg h p:ℝ) := by
  simp only [Split.inc,Pi.one_apply,one_mul]; exact Collapse.int_in hh p
lemma out_one (hh:Measurable h) (p:Pair) : Split.out h 1 p=(outDeg h p:ℝ) := by
  simp only [Split.out,Pi.one_apply,one_mul]; exact Collapse.int_out hh p

include a b c
theorem strict (hr:Strip.L g l*(r:ℝ)=cRank g l) (hk:Measurable k)
    (hg:Guard (residual g l) k) (he:WeightedLayer.value k r=WeightedLayer.value (residual g l) r) :
    ∀ᵐ v:T, (inDeg (residual g l) v.2:ℝ)≠1 → (outDeg (residual g l) (v.1,v.2.1):ℝ)≠1 →
      (k v=true ↔ incident k v<1-(r:ℝ)) ∧ incident k v≠1-(r:ℝ) := by
  let u:=patch g h l k
  have hh:=measurable c.blocks.meas hk g l
  have hq:=(child_gap a c.blocks).1
  have hp:0<Strip.L g l:=sub_pos.mpr hq
  have hs:=prices_new a b c (law_one _ _) hk
  simp only [inc_one hh,out_one hh,inc_one hk,out_one hk,Pi.one_apply,integral_const,
    probReal_univ,one_smul,sub_self,mul_zero,add_zero] at hs
  filter_upwards [ι_mem₃ hq,ι_ae₃ hq (strict_j a b c hr hk hg he),at_first hs,
    measurePreserving_snd.quasiMeasurePreserving.ae hs] with v hv h₀ h₁ h₂ hn _
  obtain ⟨hl,hu⟩:=h₀ hv.1 hv.2.2
  have hi : 1-incident u (ι₃ g l v)=Strip.L g l*(incident k v-(1-(r:ℝ))) := by
    change 1-((inDeg (patch g h l k) (ι₂ g l (v.1,v.2.1)):ℝ)+outDeg (patch g h l k) (ι₂ g l v.2))=_
    rw [h₁.1,h₂.2 hn,incident]
    linarith! only [Swap.charge hr]
  have hb : u (ι₃ g l v)= !(k v) := by
    rw [show u=patch g h l k from rfl,patch,ite_eq_left (show ι₃ g l v∈cube g l from hv)]
    exact congrArg (fun x:T=> !(k x)) (Prod.ext (back_ι hq hv.1)
      (Prod.ext (back_ι hq hv.2.1) (back_ι hq hv.2.2)))
  have ht:incident k v≠1-(r:ℝ) := by
    intro ht
    rw [ht,sub_self,mul_zero] at hi
    exact hu (sub_eq_zero.mp hi).symm
  refine ⟨?_,ht⟩
  change u (ι₃ g l v)=true ↔ incident u (ι₃ g l v)<1 at hl
  rw [hb] at hl
  have hu' : incident k v>1-(r:ℝ) ↔ incident u (ι₃ g l v)<1 := by
    exact (sub_pos.symm.trans (mul_pos_iff_of_pos_left hp).symm).trans ((congrArg (0<·) hi.symm).to_iff.trans sub_pos)
  exact ⟨fun h=>lt_of_le_of_ne (le_of_not_gt fun h'=>by
    have hh:=hl.mpr (hu'.mp h');simp [h] at hh) ht,
    fun h=>by_contra fun e=>h.not_gt (hu'.mpr (hl.mp (by simp [Bool.eq_false_iff.mpr e])))⟩

#print axioms strict

end Colouring.Continuum.Residual.Arms.Swap.Lifting
