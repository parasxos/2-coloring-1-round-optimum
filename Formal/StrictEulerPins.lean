module

public import StrictResidualFinal

@[expose] public section


/-! R10. The low and high exterior truth table in each prefix representative. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Pins
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


open Hessian (W W_false W_true)
structure Outer (g h: Rule) (l:I) (v:T) : Prop where
  low : v.1<small g → v.2.1<lowerCut g → (h v=true ↔ lowerCut g<v.2.2)
  fill : small g<v.1 → v.2.1<small g → h v=true
  stop : v.1<lowerCut g → lowerCut g<v.2.1 → h v≠true
  last : small g<v.2.1 → v.2.2<small g → h v≠true
  high : v.2.1<lowerCut g → lowerCut g<v.2.2 → h v=true
  upper : σ l<v.1 → v.2.1∈Strip.band g → small g<v.2.2 → h v=true

include a b c
theorem outer : ∀ᵐ v:T, Outer g h l v := by
  filter_upwards [c.blocks.idle,OneFlat.left_pin a b,OneFlat.low_fill a b,
    CrossStrip.low_stop a c.blocks c.pure,OneFlat.low_vanish a b,
    CrossStrip.low_full a c.pure,c.blocks.cross,measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (CrossStrip.pins a c.pure))]
    with v he hp hf hx hz ho hu ht
  refine ⟨?_,?_,hx,?_,?_,fun h h' => hu h h'.1 h'.2⟩
  · intro h h'
    rw [he (.inl (fun h => h'.not_gt h.2.1)),hp h,(ht h').2]
  · intro h h'
    rw [he (.inl (fun h => h'.not_gt (a.term.sel.orient.trans_lt h.2.1)))]
    exact hf h h'
  · intro h h'
    rw [he (.inr h')]
    exact hz h h'
  intro h h'
  rw [he (.inl (fun e => h.not_gt e.2.1))]
  exact ho h h'

#print axioms outer


end Colouring.Continuum.Residual.Pins
