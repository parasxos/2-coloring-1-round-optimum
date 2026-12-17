module

public import TreeLiftScore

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

structure Law (g:Rule) (l:I) (w v:I→ℝ) : Prop where
  outer : Bounded w
  inner : Bounded v
  outside : ∀ z:I,z∉J g l → ¬z<small g → w z=1
  pull : ∀ᵐ z:I,w (ι g l z)=v z

lemma law_one (g:Rule) (l:I) : Law g l 1 1 :=
  ⟨Bounded.one,Bounded.one,fun _ _ _=>rfl,Eventually.of_forall fun _=>rfl⟩

lemma line (hq:lowerCut g<σ l) (d:Law g l w v)
    {A B C D:I→ℝ} (ha:Bounded A) (hb:Bounded B) (hc:Bounded C) (hd:Bounded D)
    (he : ∀ z:I,z∉J g l → A z=B z) (hu:∀ᵐ z:I,z<small g → A z=0)
    (h₁ : ∀ᵐ z:I,1-A (ι g l z)=C z) (h₂ : ∀ᵐ z:I,1-B (ι g l z)=D z)
    (h₃ : (∫ z,A z)=1-q g-Strip.L g l*(∫ z,C z)) :
    (∫ z,w z*B z)=1-q g+Strip.L g l*((∫ z,v z)-1)-Strip.L g l*(∫ z,v z*D z) := by
  let G := fun z=>w z*B z-A z
  have hg:Bounded G := (d.outer.mul hb).sub ha
  have hh : G=ᵐ[volume] (J g l).indicator G := by
    filter_upwards [hu] with z hz
    by_cases h:z∈J g l
    · rw [indicator_of_mem h]
    rw [indicator_of_notMem h]
    simp only [G,←he z h]
    by_cases h':z<small g
    · rw [hz h',mul_zero,sub_zero]
    rw [d.outside z h h',one_mul,sub_self]
  have hx:(∫ z,v z-1+C z-v z*D z)=(∫ z,v z)-1+(∫ z,C z)-(∫ z,v z*D z) := by
    erw [integral_sub ((d.inner.int.sub (integrable_const (1:ℝ))).add hc.int) (d.inner.mul hd).int,
      integral_add (d.inner.int.sub (integrable_const (1:ℝ))) hc.int,
      integral_sub d.inner.int (integrable_const (1:ℝ)),integral_const,probReal_univ,one_smul]
  have ho : (∫ z,w z*B z)-(∫ z,A z)=Strip.L g l*((∫ z,v z)-1+(∫ z,C z)-(∫ z,v z*D z)) := by
    rw [←integral_sub (d.outer.mul hb).int ha.int,←hx,integral_congr_ae hh,
      integral_indicator measurableSet_Ioo,ι_integral hq hg]
    congr 1
    apply integral_congr_ae
    filter_upwards [h₁,h₂,d.pull] with z h₁ h₂ h₄
    simp only [G,h₄,←h₁,←h₂]
    ring
  linarith only [ho,h₃]

lemma same_outside (g h:Rule) (l:I) (k:Rule) (x:T) (hx:x∉cube g l) :
    bits h x=bits (patch g h l k) x := by rw [←bit_as,←bit_as,patch,ite_eq_right hx]

lemma pins_in (hf:Measurable h) (p:Pair) : Bounded (fun z=>bits h (z,p)) :=
  (bbits hf).comp (measurable_id.prodMk measurable_const)
lemma pins_out (hf:Measurable h) (p:Pair) : Bounded (fun z=>bits h (p.1,p.2,z)) :=
  (bbits hf).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

#print axioms line

end Colouring.Continuum.Residual.Arms.Swap.Lifting
