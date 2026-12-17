module

public import StrictMatchOffer
public import SharpMatchWing

@[expose] public section


/-! K07. Ordered prices and exterior pins remain valid after every reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open ResetData
variable (a:Source g r) (c:Fresh g h r l p) (o:WeightedLayer.Stable g r)


include a c

lemma bounds : ∀ᵐ v:T,(v.1<lowerCut g → cEdge g r<v.2.1 → h v≠true) ∧
    (endT g<v.2.1 → v.2.2<endT g → h v≠true) := by
  filter_upwards [Layer.cut_cap a,c.idle,a.pins.last] with v hv hi ho
  constructor
  · intro hx hy
    rw [hi (.inl (fun h => hx.not_gt h.1))]
    exact hv hx hy
  intro hy hz
  rw [hi (.inr hz)]
  exact fun h => hy.not_gt ((ho hz).mp h).1

lemma out_charge : ∀ᵐ v:Pair,endT g<v.2 → D h v.1 v.2≤1-t g := by
  filter_upwards [ae_after (bounds a c)] with v hv h
  rw [t,q,←length]
  apply len_ae
  filter_upwards [hv,volume.ae_ne (endT g)] with x hx hn hh
  exact lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => hx.2 h h' hh) hn.symm

lemma in_charge : ∀ᵐ v:Pair,lowerCut g<v.1 → N h v.1 v.2 ≤ 1-t g := by
  filter_upwards [ae_before c.idle,ae_before a.pins.first] with v hv hi h
  rw [t,q,←length]
  apply len_ae
  filter_upwards [hv,hi,volume.ae_ne (endT g)] with x hx he hn hh
  refine lt_of_le_of_ne (α := I) (le_of_not_gt fun h' => h.not_gt ((he h').mp ?_).1) hn.symm
  exact (hx (.inl (fun h => (h'.trans a.pins.order).not_gt h.1))).symm.trans hh

lemma upper_pin : ∀ᵐ v:T,σ l<v.1 → lowerCut g<v.2.1 → v.2.1<σ l → lowerCut g<v.2.2 →
    h v=true := by
  filter_upwards [c.cube] with v hv hx hy hy' hz
  by_contra hn
  exact hy'.not_gt ((hv ((a.qedge.trans_le (Fresh.span a c)).trans hx) hy hz (.inl hx)).mp hn).1

omit a in
lemma earlier : ∀ᵐ v:T,lowerCut g<v.1 → lowerCut g<v.2.1 → v.2.1<v.2.2 → σ l<v.2.2 →
    h v=true := by
  filter_upwards [c.cube,measurePreserving_snd.quasiMeasurePreserving.ae
    (measurePreserving_fst.quasiMeasurePreserving.ae c.blocks.interior)] with v hv hi hx hy hz hz'
  by_contra hn
  obtain ⟨hl,_,hlo⟩:=(hv hx hy (hy.trans hz) (.inr (.inr hz'))).mp hn
  exact hz.not_gt (hlo.trans (hi hl).2.1)

include o
lemma force : ∀ᵐ v:T,lowerCut g<v.2.1 → N h v.1 v.2.1+D h v.2.1 v.2.2<1-(r:ℝ) →
    h v=true := by
  have mp : MeasurePreserving (Prod.swap:Pair→Pair) volume volume:=Measure.measurePreserving_swap
  filter_upwards [o.strict _ c.meas c.guard c.value,
    at_first (mp.quasiMeasurePreserving.ae a.pins.state.flip.active),
    measurePreserving_snd.quasiMeasurePreserving.ae a.pins.state.active] with x hx h₁ h₂ he hl
  exact (hx (fun h => he.not_gt (h₂ h).1) (fun h => he.not_gt ((h₁ h).1.trans a.pins.order))).1.mpr hl

#print axioms force
#print axioms out_charge

end Colouring.Continuum.Residual.Arms.Step

