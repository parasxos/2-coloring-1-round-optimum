module

public import TreeSegmentJoin
public import StrictLiftKernel

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

structure Ready (f:Rule) (r:I) : Prop where
  fit : Fitted f r
  closed : upperCut f=plateauCut f
  closed' : upperCut (flipOuter f)=plateauCut (flipOuter f)
  order : plateauRank f<plateauRank (flipOuter f)
  cap : ∀ᵐ x:I,x<plateauRank f → upperTrace f x≤plateauRank (flipOuter f)
  floor : ∀ᵐ x:I,lowerCut f<x → plateauRank f≤upperTrace f x

lemma ready_of (d:HasSegment f r) (ho:Stable f r)
    (hl:WeightedLayer.Pinned f r) (hr:WeightedLayer.Pinned (flipOuter f) r) : Ready f r := by
  obtain ⟨δ,Q,z,hz⟩:=d
  exact ⟨z.terminal ho hl hr hz,z.left_closed ho,z.edge_len,z.plateau_bound.trans_lt z.X_lt,
    z.before ho,WeightedLayer.trace_floor z.meas z.alt z.response z.stem⟩

include a b c in
theorem ready (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0) :
    (forwardCaps g l ∧ Ready (residual g l) r) ∨
    (reverseCaps g l ∧ Ready (flipOuter (residual g l)) r) := by
  have ho:=Lifting.stable a b c hr
  have ht:=transport_at a b c hp hr
  rcases segments a b c hp hr hn with ⟨hl,d⟩|⟨hl,d⟩
  · exact .inl ⟨hl,ready_of d ho ht.pin ht.pin'⟩
  exact .inr ⟨hl,ready_of d (rev_stable ht.meas ht.alt ho) ht.pin' ht.pin⟩

namespace Ready
variable (d:Ready f r)
include d
lemma high_eq : highRank f=plateauRank f := Subtype.ext d.closed
lemma high_eq' : highRank (flipOuter f)=plateauRank (flipOuter f) := Subtype.ext d.closed'
lemma band_flip : ∀ᵐ x:I,lowerCut (flipOuter f)<x → plateauRank (flipOuter f)≤upperTrace (flipOuter f) x := by
  filter_upwards [d.fit.band,d.fit.full,volume.ae_ne (plateauRank (flipOuter f))] with x hx hy hn h
  rcases hn.lt_or_gt with he|he
  · exact (hx ⟨h,he⟩).ge
  rw [hy he]
  exact (plateauRank _).2.2

lemma bitC : ∀ᵐ p:T,plateauRank (flipOuter f)<p.2.1 → (f p=true ↔ threshold f (p.1,p.2.2)=1) := by
  have mp : MeasurePreserving (fun p:T=>(p.1,p.2.2)) volume volume :=
    (MeasurePreserving.id volume).prod measurePreserving_snd
  filter_upwards [mp.quasiMeasurePreserving.ae d.fit.plateau,
    measurePreserving_fst.quasiMeasurePreserving.ae (d.cap.and ((volume.ae_ne (plateauRank f)).and
      (volume.ae_ne (1:I)))),measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (d.fit.short.and
        ((volume.ae_ne (plateauRank (flipOuter f))).and (volume.ae_ne (1:I))))),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I)))] with p hv hx hy hz hi
  refine ⟨fun h=>hv.mpr ⟨?_,?_⟩,fun h=>bit_of_lt d.fit.alt
    ((show p.2.1<1 from lt_of_le_of_ne p.2.1.2.2 hz).trans_eq h.symm)⟩
  · exact lt_of_le_of_ne (le_of_not_gt fun hu=>hi.not_ge ((threshold_of_bit d.fit.alt h).trans
      ((threshold_le_upperTrace f p.1 (lt_of_le_of_ne p.2.2.2.2 hy.2.2)).trans (hx.1 hu)))) hx.2.1.symm
  exact lt_of_le_of_ne (le_of_not_gt fun hu=>hi.not_ge ((threshold_of_bit d.fit.alt h).trans
    ((threshold_le_upperTrace (flipOuter f) p.2.2 (lt_of_le_of_ne p.1.2.2 hx.2.2)).trans
      (hy.1 hu)))) hy.2.1.symm

#print axioms bitC
end Ready

end Colouring.Continuum.Residual.Arms.Swap
