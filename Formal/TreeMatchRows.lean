module

public import TreeMatchRates

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap.Lifting
open ZPlateau Strip Large Hessian WeightedLayer PairStep
open Collapse (Bounded bbits bn byOut)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

variable {U V S : Set I}
include a b c
set_option maxHeartbeats 600000 in
theorem updated_in (hk:Measurable k) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hu:MeasurableSet U) :
    let h:=patch g h l k
    let L:=Strip.L g l
    let u:=inbound g h l U
    ∀ᵐ v:Pair,(inDeg (residual g l) v:ℝ)≠1 →
    row inward (Colouring.Continuum.diff h u) (ι₂ g l v)=L*((inDeg k v:ℝ)-volume.real U) ∧
    L^2*((1-(r:ℝ)-(outDeg k v:ℝ))*(volume.real U-inDeg k v)-
      (∫ x in U,(inDeg k (x,v.1):ℝ))+(∫ x,bits k (x,v)*(inDeg k (x,v.1):ℝ))) ≤
      row inward (linear 0 h u) (ι₂ g l v) := by
  let h₁:=patch g h l k
  have hq := (child_gap a c.blocks).1
  have hh := measurable c.blocks.meas hk g l
  have hw := adjusted_prices a b c hk
  filter_upwards [hw,measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev hw),
    ae_before (patch_map (h:=h) hq k)] with v hv hx he hn
  have ht := line_test (r:=r) (d:=outDeg k v) (w:=0) hq hu MeasurableSet.empty
    (H:=fun z => h₁ (z,ι₂ g l v)) (F:=fun z=>1-incident h₁ (z,ι₂ g l v))
    (X:=fun x=>bits k (x,v)) (R:=fun x=>(inDeg k (x,v.1):ℝ))
    (hh.comp (measurable_id.prodMk measurable_const))
    ((Bounded.const 1).sub (((bn hh).comp (measurable_id.prodMk measurable_const)).add
      (Bounded.const ((outDeg h₁ (ι₂ g l v):ℝ)))))
    ((bbits hk).comp (measurable_id.prodMk measurable_const))
    ((bn hk).comp (measurable_id.prodMk measurable_const))
    (he.mono fun x h => by rw [bit_as];exact h)
    (by filter_upwards [hx] with x h₀
        left
        change 1-(N h₁ (ι g l x) (ι g l v.1)+D h₁ (ι g l v.1) (ι g l v.2))=_
        rw [h₀.prior,hv.exact hn]
        linarith only [charge hr])
    (Eventually.of_forall fun _ hz => hz.elim)
  simp only [show (∫ x,bits k (x,v))=(inDeg k v:ℝ) from Collapse.int_in hk v,measureReal_empty,zero_mul,add_zero] at ht
  simp only [PairStep.row,linear,zero_div,sub_zero]
  exact ht

set_option maxHeartbeats 650000 in
theorem updated_out (hk:Measurable k) (hr:Strip.L g l*(r:ℝ)=cRank g l) (hv:MeasurableSet V) (hs:MeasurableSet S)
    (hS:S=∅ ∨ S=Strip.band g) :
    let h:=patch g h l k
    let L:=Strip.L g l
    let u:=outbound g h l V S
    ∀ᵐ v:Pair,(inDeg (residual g l) v:ℝ)≠1 → (lowerCut (residual g l)<v.2) →
    row outward (Colouring.Continuum.diff h u) (ι₂ g l v)=L*((outDeg k v:ℝ)-volume.real V)+volume.real S ∧
    L^2*((1-(r:ℝ)-(inDeg k v:ℝ))*(volume.real V-outDeg k v)-
      (∫ x in V,(outDeg k (v.2,x):ℝ))+(∫ x,bits k (v.1,v.2,x)*(outDeg k (v.2,x):ℝ)))+
        volume.real S*(q g-(1-q g-L*(inDeg k v:ℝ))) ≤
      row outward (linear 0 h u) (ι₂ g l v) := by
  let h₁:=patch g h l k
  have hq := (child_gap a c.blocks).1
  have hh := measurable c.blocks.meas hk g l
  have hw := adjusted_prices a b c hk
  filter_upwards [hw,measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd hw),
    ae_after (patch_map (h:=h) hq k),adjusted_band a b c k] with v hh' hx he hb hn ht
  have hu := line_test (r:=r) (d:=inDeg k v) (w:=q g-N h₁ (ι g l v.1) (ι g l v.2)) hq hv hs
    (H:=fun z => h₁ (ι g l v.1,ι g l v.2,z)) (F:=fun z=>1-incident h₁ (ι g l v.1,ι g l v.2,z))
    (X:=fun x=>bits k (v.1,v.2,x)) (R:=fun x=>(outDeg k (v.2,x):ℝ))
    (hh.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    ((Bounded.const 1).sub ((Bounded.const ((inDeg h₁ (ι₂ g l v):ℝ))).add
      ((byOut hh).comp (measurable_const.prodMk measurable_id))))
    ((bbits hk).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    ((byOut hk).comp (measurable_const.prodMk measurable_id))
    (he.mono fun x h => by rw [bit_as];exact h)
    (by filter_upwards [hx] with x h₀
        change 1-(N h₁ (ι g l v.1) (ι g l v.2)+D h₁ (ι g l v.2) (ι g l x))=_ ∨
          1-(N h₁ (ι g l v.1) (ι g l v.2)+D h₁ (ι g l v.2) (ι g l x))≤_ ∧ _
        rw [hh'.prior]
        left
        rw [h₀.exact (fun e=>ht.not_gt (h₀.active e).1)]
        linarith only [charge hr])
    (by rcases hS with hS|hS
        · rw [hS];exact Eventually.of_forall fun _ hz=>hz.elim
        rw [hS]
        exact hb ht hn)
  simp only [show (∫ x,bits k (v.1,v.2,x))=(outDeg k v:ℝ) from Collapse.int_out hk v,h₁,hh'.prior] at hu
  simp only [PairStep.row,linear,zero_div,sub_zero]
  exact hu

#print axioms updated_in
#print axioms updated_out
end Colouring.Continuum.Residual.Arms.Swap.Lifting
