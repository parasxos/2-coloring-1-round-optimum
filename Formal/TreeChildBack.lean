module

public import TreeChildFront

@[expose] public section


/-! W03. The final marked slot has one additional term from the last
strip. Its associated incoming degree is fixed. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {g h : Rule} {l w : I} {p : Blocks} {r m : ℝ} {ρ : I → I}
  {F : I → ℝ} (a : Board g h l w p r ρ) (b : Shift g l w r F m)

include a
lemma before_strip : ∀ᵐ v:Pair, v.1∈J g l ∪ E₁ l w → v.2∈E₁ l w →
    N h v.1 v.2=1-q g := by
  filter_upwards [ae_before a.shell,measurePreserving_fst.quasiMeasurePreserving.ae a.geometry]
    with v hv hg hx hy
  rw [show q g=(lowerCut g:ℝ) from rfl,← ResetData.length]
  apply measureReal_congr
  filter_upwards [hv,volume.ae_ne (lowerCut g)] with z hz he
  rcases hx with hx|hx
  · rcases lt_or_gt_of_ne he with h|h
    · exact iff_of_false (hz.stop h hx.1) h.not_gt
    exact iff_of_true (hz.late h hx hy.1) h
  rcases lt_or_gt_of_ne he with h|h
  · exact iff_of_false (hz.stop h (a.order.trans hx.1)) h.not_gt
  refine iff_of_true ?_ h
  by_contra hn
  have he := ((hz.P h hx.1 (a.order.trans hy.1)).mp hn).2
  rw [(hg.base hx).1] at he
  exact he.not_gt hy.1

include b
lemma active_back : ∀ᵐ v:Pair, dB h F v≠0 →
    v∈J g l ×ˢ J g l ∨ v∈(J g l ∪ E₁ l w) ×ˢ E₁ l w := by
  filter_upwards [ae_after a.shell,measurePreserving_snd.quasiMeasurePreserving.ae a.geometry,
    measurePreserving_fst.quasiMeasurePreserving.ae (zone g l),
    measurePreserving_snd.quasiMeasurePreserving.ae (zone g l),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne w)] with v hv hg hx hy hw hn
  by_contra hb
  apply hn
  have hu (hℓ : v.2<lowerCut g) : dB h F v=0 := by
    apply b.constant (v:=0)
    filter_upwards [hv] with z hz he
    rw [W_true (hz.high hℓ (a.sandwich (b.supp _ he)).1),sub_self]
  rcases hy with y|y|y|y
  · exact hu (y.trans_le a.sel.orient)
  · exact hu y.2
  · rcases lt_or_gt_of_ne (show v.1≠lowerCut g by
      rcases hx with h|h|h|h
      · exact (h.trans_le a.sel.orient).ne
      · exact h.2.ne
      · exact h.1.ne'
      exact (a.order.trans h).ne') with x|x
    · apply b.constant (v:=1)
      filter_upwards [hv] with z hz _
      rw [W_false (hz.stop x y.1),sub_zero]
    have ht : σ l < v.1 := by
      rcases hx with h|h|h|h
      · exact (x.not_gt (h.trans_le a.sel.orient)).elim
      · exact (x.not_gt h.2).elim
      · exact (hb (.inl ⟨h,y⟩)).elim
      exact h
    apply b.constant (v:=0)
    filter_upwards [hv] with z hz he
    rw [W_true (hz.early ht y (a.sel.orient.trans_lt (a.sandwich (b.supp _ he)).1)),sub_self]
  have hp (x : v.1 < lowerCut g) : dB h F v=0 := by
    apply b.constant (v:=1)
    filter_upwards [hv] with z hz _
    rw [W_false (hz.stop x (a.order.trans y)),sub_zero]
  have hh : lowerCut g < v.1 ∨ v.1 < lowerCut g := by
    rcases hx with h|h|h|h
    · exact .inr (h.trans_le a.sel.orient)
    · exact .inr h.2
    · exact .inl h.1
    exact .inl (a.order.trans h)
  rcases hh with x|x
  · rcases lt_or_gt_of_ne hg.neq with h₁|h₁
    · have h' : w < v.1 := by
        rcases lt_or_gt_of_ne hw with h'|h'
        · exfalso
          apply hb
          refine .inr ⟨?_,y,h₁⟩
          rcases hx with z|z|z|z
          · exact (x.not_gt (z.trans_le a.sel.orient)).elim
          · exact (x.not_gt z.2).elim
          · exact .inl z
          exact .inr ⟨z,h'⟩
        exact h'
      apply b.constant (v:=0)
      filter_upwards [hv] with z hz he
      have hh : h (v.1,v.2,z)=true := by
        by_contra hn
        have ha := ((hz.P x y (a.sandwich (b.supp _ he)).1).mp hn).1
        rw [(hg.base ⟨y,h₁⟩).2] at ha
        exact ha.not_gt h'
      rw [W_true hh,sub_self]
    apply b.constant (v:=if v.1<p.hi v.2 then 1 else 0)
    filter_upwards [hv] with z hz he
    have hh := a.sandwich (b.supp _ he)
    exact off_value ((hz.P x y hh.1).trans (and_iff_left (hh.2.trans_le (hg.above h₁).1)))
  exact hp x

lemma back_strip : ∀ᵐ v:Pair, v∈(J g l ∪ E₁ l w) ×ˢ E₁ l w → dB h F v=m := by
  filter_upwards [ae_after a.shell,measurePreserving_snd.quasiMeasurePreserving.ae a.geometry]
    with v hv hg h₀
  have hx : v.1∈Ioo (lowerCut g) w :=
    h₀.1.elim (fun h => ⟨h.1,h.2.trans a.last⟩) (fun h => ⟨a.order.trans h.1,h.2⟩)
  refine (b.byPart (v:=1) ?_).trans (mul_one m)
  filter_upwards [hv] with z hz
  have he (hl : lowerCut g < z) : h (v.1,v.2,z)≠true ↔ z<σ l := by
    rw [hz.P hx.1 h₀.2.1 hl,(hg.base h₀.2).1,(hg.base h₀.2).2,and_iff_right hx.2]
  constructor
  · intro hn
    rw [W_false ((he hn.1.1).mpr hn.1.2),sub_zero]
  intro hn
  rw [W_true (of_not_not (mt (he (a.order.trans hn.1)).mp hn.1.not_gt)),sub_self]

theorem back_pin : ∀ᵐ v:Pair, dB h F v≠0 → N h v.1 v.2=1-q g := by
  filter_upwards [active_back a b,before_strip a,ae_after a.shell,ae_after a.backward,ae_before a.shell]
    with v ha hp hv hf hy hn
  rcases ha hn with hj|hj
  · obtain ⟨z,hz,hz',he⟩ := b.exists_miss (A:=fun z => 1-W h v.1 v.2 z) hn hf (by
      filter_upwards [hv] with z hv hz
      rw [W_true (hv.late hj.1.1 hj.2 hz.1),sub_self])
    have hw := he hj.1 hj.2 hz (fun h => hz' (by rw [W_true h,sub_self]))
    rw [show q g=(lowerCut g:ℝ) from rfl,← ResetData.length]
    apply measureReal_congr
    filter_upwards [hw,hy,volume.ae_ne (lowerCut g),volume.ae_ne (σ l)] with z hw hy hu hz
    rcases lt_or_gt_of_ne hu with x|x
    · exact iff_of_false (hy.stop x hj.1.1) x.not_gt
    rcases lt_or_gt_of_ne hz with y|y
    · exact iff_of_true (hw ⟨x,y⟩) x
    exact iff_of_true (hy.early y hj.1 (a.sel.orient.trans_lt hj.2.1)) x
  exact hp hj.1 hj.2

#print axioms back_pin
end Colouring.Continuum.Residual.Arms
