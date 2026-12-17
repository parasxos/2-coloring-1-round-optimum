module

public import TreeChildSwapLaw

@[expose] public section


/-! W03. The gates at the two child cuts are valid on the entire
parent. In particular the HHX edge above the last strip is retained. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ} {r : ℝ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Border g l)

def Separation (g h : Rule) (l : I) (r : ℝ) : Prop :=
  ∀ᵐ v:T,v.1 ∈ J g l \ rightSet g l → v.2.1∈H g l r → v.2.2∈J g l \ leftSet g l → h v≠true

structure Phase (g h : Rule) (l : I) (r : ℝ) : Prop extends Border g l where
  pos : 0 < r
  short : r ≤ height g l+Large.gap g
  forward : Forward g h l r
  backward : Backward g h l r
  apart : Separation g h l r

lemma Phase.sa (u : Phase g h l r) : H g l r ⊆ rightSet g l :=
  H_sub (u.short.trans u.alpha.le)
lemma Phase.sb (u : Phase g h l r) : H g l r ⊆ leftSet g l :=
  H_sub (u.short.trans (by linarith only [u.short,u.pos,u.beta] : height g l+Large.gap g≤β g l))
lemma Phase.size (u : Phase g h l r) : r ≤ Strip.L g l := u.short.trans (u.alpha.le.trans (α_cap _ _))

def Zone (g : Rule) (l z : I) :=
  z<small g ∨ z∈Strip.band g ∨ z∈J g l ∨ σ l<z

lemma zone (g : Rule) (l : I) : ∀ᵐ z:I, Zone g l z := by
  filter_upwards [volume.ae_ne (small g),volume.ae_ne (lowerCut g),volume.ae_ne (σ l)]
    with z ha hb hc
  rcases lt_or_gt_of_ne ha with h|h
  · exact .inl h
  rcases lt_or_gt_of_ne hb with h'|h'
  · exact .inr (.inl ⟨h,h'⟩)
  rcases lt_or_gt_of_ne hc with h''|h''
  · exact .inr (.inr (.inl ⟨h',h''⟩))
  exact .inr (.inr (.inr h''))

structure TraceTable (g h : Rule) (l : I) (r : ℝ) (v : T) : Prop where
  left : v.1∈H g l r → v.2.1∈leftSet g l →
    (h v ≠ true ↔ v.2.2∈J g l ∧ inDeg g v.2 ≤ l ∨ v.2.2 < lowerCut g)
  right : v.2.1∈rightSet g l → v.2.2∈H g l r →
    (h v ≠ true ↔ v.1∈J g l ∧ outDeg g (v.1,v.2.1) ≤ l ∨ v.1 < lowerCut g)
  mid : v.1∉rightSet g l → v.2.1∈H g l r → v.2.2∉leftSet g l →
    (h v=true ↔ σ l < v.1 ∧ small g < v.2.2 ∨ lowerCut g < v.1 ∧ σ l < v.2.2)

variable (u : Phase g h l r)
include a b c u
theorem trace_table : ∀ᵐ v:T, TraceTable g h l r v := by
  have hq := (child_gap a c.blocks).1
  have ht := a.term.sel.orient
  filter_upwards [spectator_left a b c u.toBorder u.forward,
    spectator_right a b c u.toBorder u.backward,u.apart,
    A_zero_of a b c u.toBorder,Pins.outer a b c,c.blocks.earlier a,c.blocks.upper_pin a,
    c.blocks.wing,measurePreserving_fst.quasiMeasurePreserving.ae c.blocks.blocks.interior,
    measurePreserving_fst.quasiMeasurePreserving.ae (zone g l),
    measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
      (zone g l))] with v hL hR hC hA ho he hu hw hi hx hy
  refine ⟨?_,?_,?_⟩
  · intro hs hc
    rcases lt_or_ge (σ l) v.2.2 with hp|hp
    · exact iff_of_false (fun h => h (he hs.1.1 hc.1.1 (hc.1.2.trans hp) hp))
        (fun h => h.elim (fun h => hp.not_gt h.1.2) (fun h => hp.not_gt (h.trans hq)))
    rcases hy with h|h|h|h
    · exact iff_of_true (ho.last (ht.trans_lt hc.1.1) h) (.inr (h.trans_le ht))
    · exact iff_of_true (hA hs.1 hc h) (.inr h.2)
    · rw [hL hs hc h,and_iff_right h,or_iff_left h.1.not_gt]
    exact (hp.not_gt h).elim
  · intro hc hs
    rcases hx with h|h|h|h
    · exact iff_of_true (ho.stop (h.trans_le ht) hc.1.1) (.inr (h.trans_le ht))
    · exact iff_of_true (ho.stop h.2 hc.1.1) (.inr h.2)
    · rw [hR h hc hs,and_iff_right h,or_iff_left h.1.not_gt]
    exact iff_of_false (fun hn => hn (hu h hc.1.1 hc.1.2 hs.1.1))
      (fun p => p.elim (fun e => h.not_gt e.1.2) (fun e => h.not_gt (e.trans hq)))
  intro hs hc hs'
  constructor
  · intro hv
    have hh : lowerCut g < v.1 := by
      rcases hx with h|h|h|h
      · exact (ho.stop (h.trans_le ht) hc.1.1 hv).elim
      · exact (ho.stop h.2 hc.1.1 hv).elim
      · exact h.1
      exact hq.trans h
    rcases hy with y|y|y|y
    · exact (ho.last (ht.trans_lt hc.1.1) y hv).elim
    · exact .inl ⟨((hw hh hc.1.1 y.1 y.2 (by
        rcases hx with h|h|h|h
        · exact (hh.not_gt (h.trans_le ht)).elim
        · exact (hh.not_gt h.2).elim
        · exact (hA h (u.sb hc) y hv).elim
        exact .inl h)).mp hv).1,y.1⟩
    · rcases hx with h|h|h|h
      · exact (hh.not_gt (h.trans_le ht)).elim
      · exact (hh.not_gt h.2).elim
      · exact (hC ⟨h,hs⟩ hc ⟨y,hs'⟩ hv).elim
      exact .inl ⟨h,ht.trans_lt y.1⟩
    exact .inr ⟨hh,y⟩
  rintro (⟨hp,hy'⟩|⟨hh,hp⟩)
  · rcases hy with y|y|y|y
    · exact (hy'.not_gt y).elim
    · exact (hw (hq.trans hp) hc.1.1 y.1 y.2 (.inl hp)).mpr
        ⟨hp,hc.1.2.trans_le (hi hp).1⟩
    · exact hu hp hc.1.1 hc.1.2 y.1
    exact hu hp hc.1.1 hc.1.2 (hq.trans y)
  exact he hh hc.1.1 (hc.1.2.trans hp) hp

#print axioms trace_table
end Colouring.Continuum.Residual.Arms
