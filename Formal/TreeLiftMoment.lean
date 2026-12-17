module

public import TreeLiftScore
public import TreeWeightedMove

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

open Colouring.Tree
lemma as_slots (hk:Measurable k) (hv:Bounded v) (τ:ℝ) :
    score k τ v=WeightedLayer.residual k τ v := by
  let A:=fun x:T=> Split.mass₃ v x * bits k x
  let B:=fun p:Tree.Quad=>Tree.power₄ v p * Collapse.coll k p
  let F:=fun p:Tree.Quad=>v p.1*A p.2
  have ha:Bounded A:=(Split.b₃ hv).mul (bbits hk)
  have hb:Bounded B:=(Split.b₄ hv).mul (Collapse.bcoll hk)
  have hf:Bounded F:=(hv.comp measurable_fst).mul (ha.comp measurable_snd)
  have hm:MeasurePreserving (fun p:Q=>(p 1,p 2,p 3)) volume volume :=
    measurePreserving_snd.comp order4_pres
  have hm' : (∫ x:Q,v (x 1)*(v (x 2)*v (x 3))*meanField (event k) x)=moment k v :=
    (integral_map hm.aemeasurable ha.meas.aestronglyMeasurable).symm.trans (by rw [hm.map_eq];rfl)
  have hj : (∫ x:Q,power₄ v (order4 x)*jointField (event k) x)=∫ p,B p := by
    refine Eq.trans ?_ ((integral_map order4_pres.aemeasurable hb.meas.aestronglyMeasurable).symm.trans
      (by rw [order4_pres.map_eq]))
    apply integral_congr_ae
    filter_upwards with x
    unfold B jointField Collapse.coll bits
    by_cases h:left (order4 x)∈event k <;> by_cases h':(order4 x).2∈event k <;>
      simp [indicator,both,h,h']
  have hu : Split.value k v = (∫ z,v z)*moment k v-∫ p,B p := by
    rw [show (∫ z,v z)*moment k v=(∫ p,F p) from
      (integral_prod_mul (μ:=volume) (ν:=volume) v A).symm,←integral_sub hf.int hb.int]
    apply integral_congr_ae
    filter_upwards with p
    simp only [F,A,B,power₄,Split.mass₃];ring
  rw [score,hu,WeightedLayer.residual,hm',hj]
  ring

#print axioms as_slots

end Colouring.Continuum.Residual.Arms.Swap.Lifting
