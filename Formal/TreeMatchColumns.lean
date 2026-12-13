import TreeMatchApprox

open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
open WeightedLayer (Guard Stable plateauLength)
variable {g h k:Rule} {r x y l β d w i j : I} {p:Blocks}

namespace Layer
open ResetData PairStep
open Hessian (N D)
open Strip.Layer (extendRule)
variable {Y Z J:Set I} {m u : I}

variable (a:Source g r) (c:Fresh g h r l p) (o:Stable g r) (t:Layer g h r l β)

/-! K07. The unvisited incoming prices do not depend on the column
chosen in the new strip. -/

include a c t
lemma common :
    ∃ n:I→ℝ,∀ᵐ i, i ∈ Ioo (σ β) (σ l) → ∀ᵐ x, x ∈ Strip.J g l → N h x i = n x := by
  refine ⟨fun x=>volume.real {z:I|lowerCut g<z ∨ x<upperTrace g z},?_⟩
  filter_upwards [ae_rev (ae_before ((from_right c t).and (c.idle.and a.exterior)))] with i hi hi'
  filter_upwards [hi] with x hx hx'
  refine measureReal_congr (show {z:I|h (z,x,i)=true} =ᵐ[volume] _ from ?_)
  filter_upwards [hx,volume.ae_ne (lowerCut g)] with z hz hn
  change (h (z,x,i)=true)=(lowerCut g<z ∨ x<upperTrace g z)
  apply propext
  rcases lt_or_gt_of_ne hn with h₀|h₀
  · rw [hz.2.1 (.inl (fun h=>h₀.not_gt h.1)),hz.2.2 h₀ ((t.gap a).trans hi'.1)]
    exact ⟨Or.inr,fun h=>h.resolve_left h₀.not_gt⟩
  exact iff_of_true (hz.1 h₀ hx' ((a.qedge.trans (t.gap a)).trans hi'.1) (.inr hi'.1)) (.inl h₀)

omit t in
lemma charge_outside : ∀ᵐ v:Pair,lowerCut (flipOuter g)<v.2 → D h v.1 v.2 ≤ 1-ZPlateau.t g := by
  filter_upwards [ae_after (c.idle.and a.pins.last)] with u hu ht
  rw [ZPlateau.t,q,←ResetData.length]
  apply len_ae
  filter_upwards [hu,volume.ae_ne (endT g)] with z hz hn he
  exact lt_of_le_of_ne (le_of_not_gt fun h => ht.not_gt
    ((hz.2 h).mp ((hz.1 (.inr h)).symm.trans he)).1) hn.symm

lemma costs : ∀ᵐ j:I, j∈Ioo (lowerCut g) (σ β) →
    ∀ᵐ z, lowerCut (flipOuter g)<z → D h j z ≤ (σ l:ℝ)-r := by
  filter_upwards [ae_fwd (charge_outside a c)] with j hj _
  filter_upwards [hj] with z hz hi
  refine le_trans (hz hi) ?_
  rw [unitInterval.coe_symm_eq]
  linarith only [show (β:ℝ)<ZPlateau.t g-r from t.low,show (l:ℝ)<β from t.wider]

lemma conditions :
    ∀ᵐ v:Pair, v.1 ∈ Ioo (σ β) (σ l) → v.2 ∈ Ioo (lowerCut g) (σ β) →
    (∀ᵐ x:I,(σ l<x → h (x,v.1,v.2)=true) ∧ (h (x,v.1,v.2)=true → σ l<x ∨ x∈Strip.J g l)) ∧
    (∀ᵐ z:I, h (v.1,v.2,z)=true → lowerCut (flipOuter g)<z) := by
  have hw:=unitInterval.symm_lt_symm.mpr t.wider
  filter_upwards [ae_before (c.cube.and (c.idle.and (cut_cap a))),
    ae_after (c.idle.and a.pins.last)] with v hin hout hv hs
  constructor
  · filter_upwards [hin,volume.ae_ne (lowerCut g),volume.ae_ne (σ l)] with x hx hn hm
    constructor
    · intro hi
      have hh:=a.qedge.trans (t.gap a)
      by_contra ht
      exact hv.2.not_gt ((hx.1 ((hh.trans hw).trans hi) (hh.trans hv.1) hs.1
        (.inl hi)).mp ht).1
    intro ht
    rcases lt_or_gt_of_ne hm with h₀|h₀
    · refine .inr ⟨lt_of_le_of_ne (le_of_not_gt ?_) hn.symm,h₀⟩
      intro hi
      exact hx.2.2 hi ((t.gap a).trans hv.1)
        ((hx.2.1 (.inl (fun h=>hi.not_gt h.1))).symm.trans ht)
    exact .inl h₀
  filter_upwards [hout,volume.ae_ne (lowerCut (flipOuter g))] with z hz hn ht
  refine lt_of_le_of_ne (le_of_not_gt ?_) hn.symm
  intro hi
  exact (a.pins.order.trans hs.1).not_gt ((hz.2 hi).mp ((hz.1 (.inr hi)).symm.trans ht)).1

#print axioms common
#print axioms conditions
end Layer
end Colouring.Continuum.Residual.Arms.Step
