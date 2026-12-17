module

public import SharpLiftSep

@[expose] public section


/-! W12. Exact interval bounds, before passing to the terminal limit. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip
open Hessian (N D W W_false W_true)
open WeightedLayer (selected Pinned pairValue HighTest)
open Collapse (Bounded)
variable {f:Rule} {r x y : I} (d:State f r)
include d

def central (f:Rule) (r x:I) := 2*(1-(r:ℝ))-face f x-middle f x+
  (r:ℝ)*(1-q f-WeightedLayer.rise f x)-face (flipOuter f) x+full f

lemma State.high_low :
    ∀ᵐ p:Pair,p.2<1 → p.1<lowerCut f → upperTrace f p.1<p.2 →
    central f r p.1-middle f p.2≤kernel f r p ∧ kernel f r p≤central f r p.1+tolerance f p.2 := by
  filter_upwards [d.outer_cost,d.full_price,d.sep_bounds,d.nondegenerate,
    measurePreserving_fst.quasiMeasurePreserving.ae d.sep_exact] with p ho hv hs hn he hy hx hh
  rw [he hx] at hs
  rw [kernel,hv hy (hn.mpr ⟨hx,hh⟩),central]
  constructor
  · linarith only [hs.1,(ho hy).2]
  linarith only [hs.2,(ho hy).1]

lemma State.high_mix :
    ∀ᵐ p:Pair,p.2<1 → p.1<lowerCut f → p.1<lowerCut (flipOuter f) →
    upperTrace f p.1<p.2 → upperTrace (flipOuter f) p.1<p.2 →
    bridge f r p - (mix f r-(r:ℝ)*WeightedLayer.rise (flipOuter f) p.1-
      (r:ℝ)*WeightedLayer.rise f p.1) ∈
        Icc (-2*middle f p.2) (tolerance f p.2+tolerance (flipOuter f) p.2) := by
  filter_upwards [d.high_low,d.flip.high_low] with p h₁ h₂ hy hx hz ht hu
  obtain ⟨ha,hb⟩:=h₁ hy hx ht
  obtain ⟨hc,hd⟩:=h₂ hy hz hu
  rw [central,middle_flip d.meas,middle_flip d.meas,full_eq d.flip] at hc
  rw [central,middle_flip d.meas,full_eq d.flip] at hd
  rw [central,full_eq d] at ha hb
  rw [bridge,←kernel_flip f r p.swap,Prod.swap_swap,m₁]
  simp only [mix,t,show flipOuter (flipOuter f)=f from rfl] at hc hd ⊢
  constructor
  · linarith only [ha,hc]
  linarith only [hb,hd]

lemma State.high_self (ho:∀ᵐ x:I,lowerCut f<x → upperTrace f x=1)
    (ht:HighTest (flipOuter f) r) :
    ∀ᵐ p:Pair,p.1<1 → p.2<1 → lowerCut f<p.1 → lowerCut (flipOuter f)<p.1 →
      lowerCut f<p.2 → lowerCut (flipOuter f)<p.2 →
      HH f r 0 - 2*tolerance f p.1-tolerance (flipOuter f) p.1-middle f p.2 ≤ self f r p := by
  filter_upwards [d.outer_cost,d.sep_bounds,Measure.measurePreserving_swap.quasiMeasurePreserving.ae ht]
    with p hc hs hv hx hy h₁ h₂ h₃ h₄
  have hw : WeightedLayer.endpoint f r≤pairValue f r p :=
    (WeightedLayer.null_lower d.flip.meas d.flip.alt ho hx r).trans
      ((hv h₄ h₃ h₂ h₁).trans_eq (by
        rw [pairValue,pairValue,add_comm ((inDeg _ _:I):ℝ),mul_comm ((inDeg _ _:I):ℝ),sub_right_comm]
        rfl))
  have hm : 0≤ middle f p.1 := integral_nonneg (fun _=>(outDeg f _).2.1)
  rw [self,kernel,m₁,HH,tolerance,tolerance]
  rw [WeightedLayer.endpoint] at hw
  have hf:=full_eq d.flip
  change full (flipOuter f)=t f*(1-t f)-WeightedLayer.total (flipOuter f) at hf
  linarith only [hw,hm,d.sep_min p.1,hs.1,(hc hy).2,full_eq d,hf]

#print axioms State.high_mix
#print axioms State.high_self
end Colouring.Continuum.Residual.Arms.Lift
