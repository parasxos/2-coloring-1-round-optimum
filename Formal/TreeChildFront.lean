module

public import TreeChildDirection

@[expose] public section


/-! W03. The first marked slot can change only on the two free
blocks RRR and RRX. A change at a residual pair pins the next degree. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ) (b : Shift g l w r F m)

lemma off_value {x i y:I} {p:Prop} [Decidable p] (he : h (x,i,y)≠true ↔ p) :
    1-W h x i y = if p then 1 else 0 := by
  by_cases hp : p
  · rw [ite_eq_left hp,W_false (he.mpr hp),sub_zero]
  rw [ite_eq_right hp,W_true (of_not_not (mt he.mp hp)),sub_self]

include a b
lemma active_front : ∀ᵐ v:Pair, nB h F v≠0 →
    v.1∈J g l ∧ v.2∈J g l ∪ Strip.band g := by
  have ht := a.sel.orient
  filter_upwards [ae_before a.shell,ae_before a.inner,
    measurePreserving_fst.quasiMeasurePreserving.ae a.geometry,
    measurePreserving_fst.quasiMeasurePreserving.ae (zone g l),
    measurePreserving_snd.quasiMeasurePreserving.ae (zone g l)] with v hv hi hg hx hy hn
  by_contra hb
  apply hn
  rcases hx with x|x|x|x
  · apply b.constant (v:=0)
    filter_upwards [hv] with z hz he
    rw [W_true (hz.fill (ht.trans_lt (a.sandwich (b.supp _ he)).1) x),sub_self]
  · rcases hy with y|y|y|y
    · apply b.constant (v:=1)
      filter_upwards [hv] with z hz _
      rw [W_false (hz.last x.1 y),sub_zero]
    · apply b.constant (v:=0)
      filter_upwards [hv,hi] with z hz hu he
      rcases b.supp _ he with h|h
      · rw [W_true (hu.B h x y),sub_self]
      rw [W_true (hz.upper h.1 x y.1),sub_self]
    · apply b.constant (v:=0)
      filter_upwards [hv] with z hz _
      rw [W_true (hz.high x.2 y.1),sub_self]
    apply b.constant (v:=0)
    filter_upwards [hv] with z hz _
    rw [W_true (hz.high x.2 (a.order.trans y)),sub_self]
  · rcases hy with y|y|y|y
    · apply b.constant (v:=1)
      filter_upwards [hv] with z hz _
      rw [W_false (hz.last (ht.trans_lt x.1) y),sub_zero]
    · exact (hb ⟨x,.inr y⟩).elim
    · exact (hb ⟨x,.inl y⟩).elim
    apply b.constant (v:=0)
    filter_upwards [hv] with z hz he
    rw [W_true (hz.late (a.sandwich (b.supp _ he)).1 x y),sub_self]
  have hw : w ≤ p.hi v.1 := by
    rcases lt_or_gt_of_ne hg.neq with h|h
    · exact (hg.base ⟨x,h⟩).2.symm.le
    exact (h.trans (hg.above h).2).le
  have hu (y : lowerCut g<v.2) : nB h F v=0 := by
    apply b.constant (v:=if v.2<p.lo v.1 then 1 else 0)
    filter_upwards [hv] with z hz he
    have hh := a.sandwich (b.supp _ he)
    exact off_value ((hz.P hh.1 x y).trans (and_iff_right (hh.2.trans_le hw)))
  rcases hy with y|y|y|y
  · apply b.constant (v:=1)
    filter_upwards [hv] with z hz _
    rw [W_false (hz.last (ht.trans_lt (a.order.trans x)) y),sub_zero]
  · apply b.constant (v:=1)
    filter_upwards [hv] with z hz he
    rw [W_false (hz.wing (a.sandwich (b.supp _ he)) x y),sub_zero]
  · exact hu y.1
  exact hu (a.order.trans y)

theorem front_pin : ∀ᵐ v:Pair, nB h F v≠0 → v.2∈J g l →
    D h v.1 v.2=1-t g ∧ dB h F v=0 := by
  filter_upwards [active_front a b,ae_before a.shell,ae_before a.forward,ae_after a.shell]
    with v ha hv hf hy hn hj
  have hx := (ha hn).1
  obtain ⟨z,hz,hz',he⟩ := b.exists_miss (A:=fun z => 1-W h z v.1 v.2) hn hf (by
    filter_upwards [hv] with z hv hz
    rw [W_true (hv.early hz.1 hx (a.sel.orient.trans_lt hj.1)),sub_self])
  have hw := he hz hx hj (fun h => hz' (by rw [W_true h,sub_self]))
  have hi : ∀ᵐ z:I, h (v.1,v.2,z)=true ↔ small g<z := by
    filter_upwards [hw,hy,zone g l] with z hw hy hu
    rcases hu with x|x|x|x
    · exact iff_of_false (hy.last (a.sel.orient.trans_lt hj.1) x) x.not_gt
    · exact iff_of_true (hw (.inr x)) x.1
    · exact iff_of_true (hw (.inl x)) (a.sel.orient.trans_lt x.1)
    exact iff_of_true (hy.late hx.1 hj x) (a.sel.orient.trans_lt (a.order.trans x))
  constructor
  · rw [show t g=(small g:ℝ) from rfl,← ResetData.length]
    exact measureReal_congr hi
  apply b.constant (v:=0)
  filter_upwards [hi] with z he hn
  rw [W_true (he.mpr (a.sel.orient.trans_lt (a.sandwich (b.supp _ hn)).1)),sub_self]

#print axioms front_pin
end Colouring.Continuum.Residual.Arms
