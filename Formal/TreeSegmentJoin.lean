module

public import TreeLiftStation
public import TreeTransportFinal
public import SharpChildFinal

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

lemma rev_m (hk:Measurable k) : Tree.M (event (flipOuter k))=Tree.M (event k) :=
  (Tree.reverse_moments (event_meas hk)).2.1
lemma rev_val (hk:Measurable k) (r:I) :
    WeightedLayer.value (flipOuter k) r=WeightedLayer.value k r := by
  have he:Tree.J (event (flipOuter k))=Tree.J (event k):=(Tree.reverse_moments (event_meas hk)).2.2
  rw [WeightedLayer.value,rev_m hk,he]; rfl

theorem rev_stable (hf:Measurable f) (ha:Alternating f) (h:Stable f r) : Stable (flipOuter f) r := by
  have lift {k:Rule} (hk:Measurable k)
      (he:WeightedLayer.value k r=WeightedLayer.value (flipOuter f) r) :
      WeightedLayer.value (flipOuter k) r=WeightedLayer.value f r := by
    rw [rev_val hk,he,rev_val hf]
  constructor
  · intro k hk hg
    rw [rev_val hf,←rev_val hk]
    exact h.best _ (flipOuter_meas hk) (WeightedLayer.Segment.guard_flip hg)
  · intro k hk hg he
    rw [rev_m hf,←rev_m hk]
    exact h.tie _ (flipOuter_meas hk) (WeightedLayer.Segment.guard_flip hg) (lift hk he)
  · intro k hk ha' hg he
    rw [swap_ends hf ha,←swap_ends hk ha']
    exact h.station _ (flipOuter_meas hk) (flipOuter_alt ha') (WeightedLayer.Segment.guard_flip hg) (lift hk he)
  intro k hk hg he
  have hs:=h.strict _ (flipOuter_meas hk) (WeightedLayer.Segment.guard_flip hg) (lift hk he)
  filter_upwards [reverse_outer.quasiMeasurePreserving.ae hs] with v hv hi ho
  have hu:=hv ho hi
  unfold incident
  rw [add_comm]
  exact hu

open WeightedLayer (TerminalData plateauRank plateauLength)
abbrev Fitted (f:Rule) (r:I) :=
  TerminalData f r (plateauRank f) (plateauRank (flipOuter f)) (plateauLength f)

include a b c
theorem terminals (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0) :
    (forwardCaps g l ∧ Fitted (residual g l) r) ∨
    (reverseCaps g l ∧ Fitted (flipOuter (residual g l)) r) := by
  have ho:=Lifting.stable a b c hr
  have ht:=transport_at a b c hp hr
  rcases segments a b c hp hr hn with ⟨hl,δ,Q,d,hQ⟩|⟨hl,δ,Q,d,hQ⟩
  · exact .inl ⟨hl,d.terminal ho ht.pin ht.pin' hQ⟩
  exact .inr ⟨hl,d.terminal (rev_stable ht.meas ht.alt ho) ht.pin' ht.pin hQ⟩

#print axioms terminals

end Colouring.Continuum.Residual.Arms.Swap
