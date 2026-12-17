module

public import TreeMatchBill
public import TreeSpikeTriangle

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip
open Hessian (W N D W_true W_false)
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData pairValue)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k:Rule} {r x y l : I} {p:Blocks} {π:ℝ}

/-! K08. A simultaneous strip reset preserves both vacancy bounds at
an active pair and establishes a triangular floor for its outgoing cost. -/
namespace Fresh
variable (a:Source g r) (d:Fresh g h r l p)
include a d

lemma edge_le : cEdge g r≤σ l := by
  change (cEdge g r:ℝ)≤1-(l:ℝ)
  rw [a.edge]
  linarith only [show (l:ℝ)≤t g-r from d.size]

lemma prefix_floor : ∀ᵐ y:I,lowerCut g<y → ∀ᵐ z:I, lowerCut g<z →
      min (l:ℝ) (1-(z:ℝ)) ≤ D h y z := by
  have hq:=a.qedge.trans_le (edge_le a d)
  filter_upwards [ae_fwd (ae_after d.cube)] with y hy h₀
  filter_upwards [hy,d.blocks.interior] with z hz hi h₁
  have he : Ioi (max z (σ l)) ≤ᵐ[volume] {w:I|h (y,z,w)=true} := by
    filter_upwards [hz] with w hw ht
    obtain ⟨hl,hu⟩:=max_lt_iff.mp (show max z (σ l)<w from ht)
    by_contra hn
    obtain ⟨hx,_,he⟩:=(hw h₀ h₁ (hq.trans hu) (.inr (.inr hu))).mp hn
    exact hl.not_gt (he.trans (hi hx).2.1)
  have hv:=len_ae he
  rw [ResetData.length] at hv
  refine le_trans ?_ hv
  rcases le_total z (σ l) with h'|h'
  · rw [max_eq_right h']
    change _ ≤ 1-(1-(l:ℝ))
    rw [sub_sub_cancel]
    exact min_le_left _ _
  rw [max_eq_left h']
  exact min_le_right _ _

lemma missing :
    ∀ᵐ v:Pair,v.1∈Strip.band g → lowerCut g<v.2 →
    ∀ᵐ x:I,coreF g r≤1-(r:ℝ)-N h x v.1 ∧
      (lowerCut g≤x → N h x v.1≤N h v.1 v.2) := by
  have ha:=a.pins.state.alt
  have he:=a.qedge.trans_le (edge_le a d)
  filter_upwards [ae_before (d.idle.and a.high),measurePreserving_fst.quasiMeasurePreserving.ae
    (ae_rev (ae_before (d.idle.and (d.wing.and a.pins.first))))] with v hv hx h₁ h₂
  filter_upwards [hx,volume.ae_ne (lowerCut g),volume.ae_ne (0:I)] with x hw hn hx0
  constructor
  · have hh:{z:I|h (z,x,v.1)=true}≤ᵐ[volume] Ioi (lowerCut (flipOuter g)) := by
      filter_upwards [hw,volume.ae_ne (lowerCut (flipOuter g))]
        with z ⟨hi,_,hp⟩ hz ht
      by_contra hu
      have hl:=lt_of_le_of_ne (α := I) (le_of_not_gt hu) hz
      have hb : g (z,x,v.1)=true :=
        (hi (.inl (fun h=>hl.not_gt (a.pins.order.trans h.1)))).symm.trans ht
      have hm:upperTrace g x<v.1:=((hp hl).mp hb).2
      have hxx : 0<x := lt_of_le_of_ne x.2.1 hx0.symm
      exact hm.not_ge (h₁.2.le.trans (lowerCut_le_upperTrace g hxx))
    have hu : N h x v.1 ≤ 1-t g := (len_ae hh).trans_eq (ResetData.length _)
    unfold coreF
    linarith only [hu]
  intro hx'
  have hu:=lt_of_le_of_ne hx' hn.symm
  apply len_ae
  filter_upwards [hw,hv] with z ⟨hi,hb,_⟩ ⟨he',hp⟩ ht
  rw [he' (.inl (fun h=>h₁.2.not_gt h.2.1))]
  by_cases hz:σ l<z
  · exact hp ((edge_le a d).trans_lt hz) h₁.2 h₂
  have hf : fixed (lowerCut g) l z x v.1 := by
    rintro ⟨h,_,h'⟩
    exact hz (((hb h hu h₁.1 h₁.2 (h'.imp_right
      (fun hi=>hi.resolve_right (h₁.2.trans he).not_gt))).mp ht).1)
  exact ha le_rfl (h₁.2.trans hu).le (h₁.2.trans h₂).le ((hi (.inl hf)).symm.trans ht)

end Fresh

#print axioms Fresh.missing

end Colouring.Continuum.Residual.Arms.Step
