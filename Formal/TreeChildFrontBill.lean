module

public import TreeChildBack

@[expose] public section


/-! W03. Exact first-slot contribution. The gain on RRX is retained
even when the two residual arguments belong to the same low interval. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ) (b : Shift g l w r F m)

include a b
lemma band_pin : ∀ᵐ v:Pair,v.1∈H g l r → v.2∈Strip.band g →
    nB h F v=m ∧ D h v.1 v.2=1-t g := by
  filter_upwards [ae_before a.inner,ae_after a.inner,ae_before a.shell,ae_after a.shell]
    with v hi hi' hs hs' hx hy
  constructor
  · refine (b.byPart (v:=1) ?_).trans (mul_one m)
    filter_upwards [hi,hs] with z hi hs
    exact ⟨fun h => by rw [W_false (hi.band h.1 hx hy),sub_zero],
      fun h => by rw [W_true (hs.early h.1 hx.1 hy.1),sub_self]⟩
  rw [show t g=(small g:ℝ) from rfl,← ResetData.length]
  apply measureReal_congr
  filter_upwards [hi',hs',volume.ae_ne (small g),volume.ae_ne (lowerCut g)] with z hi hs ht hq
  rcases lt_or_gt_of_ne ht with h|h
  · exact iff_of_false (hs.last hy.1 h) h.not_gt
  rcases lt_or_gt_of_ne hq with h'|h'
  · exact iff_of_true (hi.B hx hy ⟨h,h'⟩) h
  exact iff_of_true (hs.high hy.2 h') h

lemma front_charge :
    ∀ᵐ v:Pair,(F v.1+F v.2)*nB h F v*D h v.1 v.2 =
      (H g l r ×ˢ J g l).indicator (fun z => F z.1 * incomingTrace g l (ρ z.1,z.2)) v *
        (m*(1-t g)) + (H g l r ×ˢ Strip.band g).indicator (fun z => F z.1) v * (m*(1-t g)) := by
  filter_upwards [active_front a b,front_pin a b,band_pin a b,ae_before a.inner,ae_before a.shell]
    with v ha hp hc hi hs
  have ht := a.sel.orient
  have h₀ : F v.2*nB h F v=0 := by
    by_cases hn : nB h F v=0
    · exact mul_eq_zero_of_right _ hn
    obtain ⟨hx,hy⟩ := ha hn
    suffices F v.2=0 by rw [this,zero_mul]
    by_contra hb
    rcases b.supp _ hb with hy'|hy'
    · apply hn
      apply b.constant (v:=0)
      filter_upwards [hi,hs] with z hi hs he
      rcases b.supp _ he with h|h
      · rw [W_true (hi.square h hx hy'),sub_self]
      rw [W_true (hs.early h.1 hx (ht.trans_lt hy'.1.1)),sub_self]
    exact hy.elim (fun h => hy'.1.not_gt h.2) (fun h => hy'.1.not_gt (h.2.trans a.order))
  rw [add_mul,h₀,add_zero]
  by_cases hx : v.1∈H g l r
  · rcases em (v.2∈J g l) with hy|hy
    · have h₁ : nB h F v=m*incomingTrace g l (ρ v.1,v.2) := by
        apply b.byPart
        filter_upwards [hi,hs] with z hi hs
        exact ⟨fun h => hi.left h hx hy,
          fun h => by rw [W_true (hs.early h.1 hx.1 (ht.trans_lt hy.1)),sub_self]⟩
      rw [indicator_of_mem (show v∈H g l r ×ˢ J g l from ⟨hx,hy⟩),
        indicator_of_notMem (show v∉H g l r ×ˢ Strip.band g from fun h => h.2.2.not_gt hy.1)]
      have h₂ : nB h F v * D h v.1 v.2=nB h F v*(1-t g) := by
        by_cases hn : nB h F v=0
        · rw [hn,zero_mul,zero_mul]
        rw [(hp hn hy).1]
      rw [mul_assoc,h₂,h₁];ring
    rw [indicator_of_notMem (show v∉H g l r ×ˢ J g l from fun h => hy h.2)]
    by_cases he : v.2∈Strip.band g
    · rw [indicator_of_mem (show v∈H g l r ×ˢ Strip.band g from ⟨hx,he⟩),
        (hc hx he).1,(hc hx he).2];ring
    have hz : nB h F v=0 := of_not_not fun h => (ha h).2.elim hy he
    rw [hz,indicator_of_notMem (show v∉H g l r ×ˢ Strip.band g from fun h => he h.2)]
    ring
  have hz : F v.1=0 ∨ nB h F v=0 := or_iff_not_imp_left.mpr fun h =>
    of_not_not fun e => ((b.supp _ h).resolve_left hx).1.not_gt (ha e).1.2
  rw [indicator_of_notMem (show v∉H g l r ×ˢ J g l from fun h => hx h.1),
    indicator_of_notMem (show v∉H g l r ×ˢ Strip.band g from fun h => hx h.1),mul_eq_zero.mpr hz]
  ring

theorem unused : (∫ v:Pair,nB h F v*dB h F v)=0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [front_pin a b,active_front a b,active_back a b] with v hp hf hb
  by_cases h₁ : nB h F v=0
  · exact mul_eq_zero_of_left h₁ _
  refine mul_eq_zero_of_right _ (of_not_not fun h₂ => ?_)
  rcases hb h₂ with he|he
  · exact h₂ (hp h₁ he.2).2
  exact (hf h₁).2.elim (fun h => h.2.not_gt he.2.1)
    (fun h => h.2.not_gt (a.order.trans he.2.1))

#print axioms front_charge
#print axioms unused
end Colouring.Continuum.Residual.Arms
