module

public import StrictMatchLayer

@[expose] public section


/-! K07. Ordered two-site optimality on the high square under the original guard. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open PairStep ResetData
variable {u v:Rule} {S:Set Pair}

lemma tilted (hh:Measurable h) (r:I) :
    tilt (2-2*(1-(r:ℝ))) (point h) = (1-(r:ℝ))-2*WeightedLayer.value h r := by
  unfold tilt point WeightedLayer.value
  rw [agreement_event hh]
  change 1-2*mean h+2*Tree.J (event h)+(2-2*(1-(r:ℝ)))*(mean h-1/2)=
    (1-(r:ℝ))-2*((1-(r:ℝ))*mean h-Tree.J (event h))
  ring
variable (a:Source g r) (c:Fresh g h r l p) (o:WeightedLayer.Stable g r)

include a c
lemma guard_high (hs:S⊆Ioi (lowerCut g) ×ˢ Ioi (lowerCut g)) :
    WeightedLayer.Guard g (patch S h u v) := by
  have mp : MeasurePreserving (Prod.swap:Pair→Pair) volume volume:=Measure.measurePreserving_swap
  filter_upwards [c.guard,at_first (mp.quasiMeasurePreserving.ae a.pins.state.flip.active),
    measurePreserving_snd.quasiMeasurePreserving.ae a.pins.state.active] with x hx h₁ h₂ he
  have hn:x.2.1<lowerCut g:=he.elim (fun h => (h₂ h).1)
    (fun h => (h₁ h).1.trans a.pins.order)
  have hl:x.2∉S:=fun h=>hn.not_gt (hs h).1
  have hr:(x.1,x.2.1)∉S:=fun h=>hn.not_gt (hs h).2
  rw [patch,if_neg hl,if_neg hr]
  exact hx he

include o
theorem local_gain (hu:Measurable u) (hv:Measurable v) :
    ∀ᵐ z:Pair,lowerCut g<z.1 → lowerCut g<z.2 →
      PairStep.gain (2-2*(1-(r:ℝ))) h u v z≤0 := by
  let T:=Ioi (lowerCut g) ×ˢ Ioi (lowerCut g)
  have mt:MeasurableSet T:=measurableSet_Ioi.prod measurableSet_Ioi
  let t:=2-2*(1-(r:ℝ))
  have he:∀ᵐ z:Pair,T.indicator (PairStep.gain t h u v) z≤0 := by
    refine ae_nonpos ((gain_meas t c.meas hu hv).indicator mt)
      ((gain_int t c.meas hu hv).indicator mt) ?_
    intro S hs hi
    rw [setIntegral_indicator mt]
    refine le_trans ?_ (pow_le_pow_left₀ measureReal_nonneg
      (measureReal_mono (inter_subset_left (s:=S) (t:=T))) 2)
    apply patch_bound_of_comparison t c.meas hu hv _ (hs.inter mt)
      (fun x y z h h' => hi x y z h.1 h'.1)
    have hm:=patch_meas (hs.inter mt) c.meas hu hv
    have hg:=guard_high (u:=u) (v:=v) a c (show S∩T ⊆ T from inter_subset_right)
    unfold t
    rw [tilted c.meas,tilted hm,c.value]
    linarith only [o.best _ hm hg]
  filter_upwards [he] with z hz hx hy
  rwa [indicator_of_mem (show z∈T from ⟨hx,hy⟩)] at hz

#print axioms local_gain

end Colouring.Continuum.Residual.Arms.Step
