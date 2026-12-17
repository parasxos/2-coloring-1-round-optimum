module

public import TreeWeightedPairRates
public import StrictCornerPrice

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian WeightedLayer
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

open PairStep
variable {U V S : Set I}


def inbound (g h:Rule) (l:I) (U:Set I) : Rule :=
  fun v => side g l (·∈U) ∅ v.1 (h v)
def outbound (g h:Rule) (l:I) (V S:Set I) : Rule :=
  fun v => side g l (·∈V) S v.2.2 (h v)

open Collapse (bbits bn byOut)
include a b c
set_option maxHeartbeats 600000 in
theorem in_rows (hr:Strip.L g l*(r:ℝ)=cRank g l) (hu:MeasurableSet U) :
    let k:=residual g l
    let L:=Strip.L g l
    let u:=inbound g h l U
    ∀ᵐ v:Pair,(inDeg k v:ℝ)≠1 →
    row inward (diff h u) (ι₂ g l v)=L*((inDeg k v:ℝ)-volume.real U) ∧
    L^2*((1-(r:ℝ)-(outDeg k v:ℝ))*(volume.real U-inDeg k v)-
      (∫ x in U,(inDeg k (x,v.1):ℝ))+(∫ x,bits k (x,v)*(inDeg k (x,v.1):ℝ))) ≤
      row inward (linear 0 h u) (ι₂ g l v) := by
  let k := residual g l
  have hq := (child_gap a c.blocks).1
  have hk := residual_meas hq a.flat.meas
  have hh := c.blocks.meas
  have hw := rates a b c (regime a b c)
  filter_upwards [hw,measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev hw),
    ae_before (bits_map a c)] with v hv hx he hn
  have ht := line_test (r:=r) (d:=outDeg k v) (w:=0) hq hu MeasurableSet.empty
    (H:=fun z => h (z,ι₂ g l v)) (F:=fun z=>1-incident h (z,ι₂ g l v))
    (X:=fun x=>bits k (x,v)) (R:=fun x=>(inDeg k (x,v.1):ℝ))
    (hh.comp (measurable_id.prodMk measurable_const))
    ((Bounded.const 1).sub (((bn hh).comp (measurable_id.prodMk measurable_const)).add
      (Bounded.const ((outDeg h (ι₂ g l v):ℝ)))))
    ((bbits hk).comp (measurable_id.prodMk measurable_const))
    ((bn hk).comp (measurable_id.prodMk measurable_const))
    (he.mono fun x h => by rw [bit_as];exact h)
    (by filter_upwards [hx] with x h₀
        left
        change 1-(N h (ι g l x) (ι g l v.1)+D h (ι g l v.1) (ι g l v.2))=_
        rw [h₀.prior,hv.exact hn]
        unfold k
        linarith only [charge hr])
    (Eventually.of_forall fun _ hz => hz.elim)
  simp only [show (∫ x,bits k (x,v))=(inDeg k v:ℝ) from Collapse.int_in hk v,measureReal_empty,zero_mul,add_zero] at ht
  simp only [PairStep.row,linear,zero_div,sub_zero]
  exact ht

set_option maxHeartbeats 650000 in
theorem out_rows (hr:Strip.L g l*(r:ℝ)=cRank g l) (hv:MeasurableSet V) (hs:MeasurableSet S)
    (hS:S=∅ ∨ S=Strip.band g) :
    let k:=residual g l
    let L:=Strip.L g l
    let u:=outbound g h l V S
    ∀ᵐ v:Pair,(inDeg k v:ℝ)≠1 → (lowerCut k<v.2 ∨ (V=univ ∧ S=∅)) →
    row outward (diff h u) (ι₂ g l v)=L*((outDeg k v:ℝ)-volume.real V)+volume.real S ∧
    L^2*((1-(r:ℝ)-(inDeg k v:ℝ))*(volume.real V-outDeg k v)-
      (∫ x in V,(outDeg k (v.2,x):ℝ))+(∫ x,bits k (v.1,v.2,x)*(outDeg k (v.2,x):ℝ)))+
        volume.real S*(q g-(1-q g-L*(inDeg k v:ℝ))) ≤
      row outward (linear 0 h u) (ι₂ g l v) := by
  let k := residual g l
  have hq := (child_gap a c.blocks).1
  have hk := residual_meas hq a.flat.meas
  have hh := c.blocks.meas
  have hw := rates a b c (regime a b c)
  filter_upwards [hw,measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd hw),
    ae_after (bits_map a c),paid_band a b c (regime a b c)] with v hh' hx he hb hn ht
  have hu := line_test (r:=r) (d:=inDeg k v) (w:=q g-N h (ι g l v.1) (ι g l v.2)) hq hv hs
    (H:=fun z => h (ι g l v.1,ι g l v.2,z)) (F:=fun z=>1-incident h (ι g l v.1,ι g l v.2,z))
    (X:=fun x=>bits k (v.1,v.2,x)) (R:=fun x=>(outDeg k (v.2,x):ℝ))
    (hh.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    ((Bounded.const 1).sub ((Bounded.const ((inDeg h (ι₂ g l v):ℝ))).add
      ((byOut hh).comp (measurable_const.prodMk measurable_id))))
    ((bbits hk).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
    ((byOut hk).comp (measurable_const.prodMk measurable_id))
    (he.mono fun x h => by rw [bit_as];exact h)
    (by filter_upwards [hx] with x h₀
        change 1-(N h (ι g l v.1) (ι g l v.2)+D h (ι g l v.2) (ι g l x))=_ ∨
          1-(N h (ι g l v.1) (ι g l v.2)+D h (ι g l v.2) (ι g l x))≤_ ∧ _
        rw [hh'.prior]
        unfold k
        rcases ht with ht|⟨ht,_⟩
        · left
          rw [h₀.exact (fun e=>ht.not_gt (h₀.active e).1)]
          linarith only [charge hr]
        right
        rw [ht,indicator_of_mem (mem_univ x)]
        exact ⟨by linarith only [h₀.after,charge hr],(bits_bounds _ _).2⟩)
    (by rcases hS with hS|hS
        · rw [hS];exact Eventually.of_forall fun _ hz=>hz.elim
        rw [hS]
        refine hb (ht.resolve_right fun h => ?_) hn
        rw [h.2] at hS
        have h₀ := band_mass a.term.sel
        rw [← hS,measureReal_empty] at h₀
        exact (d_pos a c).ne h₀)
  simp only [show (∫ x,bits k (v.1,v.2,x))=(outDeg k v:ℝ) from Collapse.int_out hk v,hh'.prior] at hu
  simp only [PairStep.row,linear,zero_div,sub_zero]
  exact hu

#print axioms in_rows
#print axioms out_rows
end Colouring.Continuum.Residual.Arms.Swap
