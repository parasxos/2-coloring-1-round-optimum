module

public import TreeSwapExisting

@[expose] public section


/-! R13 and W06. The two remaining resident patches, including the
asymmetric edge between the last strip and the residual. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
variable {f g h : Rule} {e X s m l w x z : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable (hg:Selected g) (hq:lowerCut g<σ l) (hw:σ l<w)
  (hx:x∈J g l) (hz:z∈E₁ l w) {v:Pair} (i:Typical g h l w p x v)
  (j:Typical g h l w p z v) (hi:Zone g l v.1) (hj:Zone g l v.2)
  (gi : Last p l w v.1) (gj : Last p l w v.2) (hh:Measurable h)

include hg hq hw hx hz i j hi hj gi gj in
lemma typical_right :
    (orig h hh x).R v=tr g l w (citizen g h l x) (orig h hh z) v := by
  have ht := hg.orient
  change W h v.1 v.2 x=_
  unfold tr
  by_cases h₁ : v∈J g l ×ˢ J g l
  · rw [piecewise_eq_of_mem _ _ _ h₁]
    exact (sub_sub_cancel _ _).symm
  rw [piecewise_eq_of_notMem _ _ _ h₁]
  by_cases h₂ : v∈(J g l ∪ E₁ l w) ×ˢ E₁ l w
  · rw [piecewise_eq_of_mem _ _ _ h₂]
    have hm : v.1∈Ioo (lowerCut g) w :=
      h₂.1.elim (fun h => ⟨h.1,h.2.trans hw⟩) (fun h => ⟨hq.trans h.1,h.2⟩)
    have hr := i.rgt.P hm.1 h₂.2.1 hx.1
    rw [(gj.base h₂.2).1,(gj.base h₂.2).2] at hr
    exact W_false (hr.mpr ⟨hm.2,hx.2⟩)
  rw [piecewise_eq_of_notMem _ _ _ h₂]
  change _=W h v.1 v.2 z
  have hu := hq.trans hz.1
  have hlt (u : v.2<lowerCut g) : W h v.1 v.2 x=W h v.1 v.2 z := by
    rw [W_true (i.rgt.high u hx.1),W_true (j.rgt.high u hu)]
  rcases hj with y|y|y|y
  · exact hlt (y.trans_le ht)
  · exact hlt y.2
  · rcases hi with q|q|q|q
    · rw [W_false (i.rgt.stop (q.trans_le ht) y.1),W_false (j.rgt.stop (q.trans_le ht) y.1)]
    · rw [W_false (i.rgt.stop q.2 y.1),W_false (j.rgt.stop q.2 y.1)]
    · exact (h₁ ⟨q,y⟩).elim
    rw [W_true (i.rgt.early q y (ht.trans_lt hx.1)),W_true (j.rgt.early q y (ht.trans_lt hu))]
  have hs : lowerCut g<v.1 ∨ v.1<lowerCut g :=
    hi.elim (fun q => .inr (q.trans_le ht)) fun q => q.elim (fun q => .inr q.2)
      (fun q => q.elim (fun q => .inl q.1) (fun q => .inl (hq.trans q)))
  rcases hs with q|q
  · have hh := i.rgt.P q y hx.1
    have hh' := j.rgt.P q y hu
    suffices h (v.1,v.2,x)≠true ↔ h (v.1,v.2,z)≠true by
      by_cases h₀ : h (v.1,v.2,x)=true
      · rw [W_true h₀,W_true ((not_iff_not.mp this).mp h₀)]
      rw [W_false h₀,W_false (this.mp h₀)]
    rw [hh,hh']
    rcases lt_or_gt_of_ne gj.neq with y'|y'
    · have h₀ : ¬v.1<p.hi v.2 := by
        rw [(gj.base ⟨y,y'⟩).2]
        intro h
        apply h₂
        refine ⟨?_,y,y'⟩
        rcases hi with j|j|j|j
        · exact (q.not_gt (j.trans_le ht)).elim
        · exact (q.not_gt j.2).elim
        · exact .inl j
        exact .inr ⟨j,h⟩
      simp only [h₀,false_and]
    rw [and_iff_left ((hx.2.trans hw).trans_le (gj.above y').1),
      and_iff_left (hz.2.trans_le (gj.above y').1)]
  rw [W_false (i.rgt.stop q (hq.trans y)),W_false (j.rgt.stop q (hq.trans y))]

include hg hq hx hz i j hi hj gi in
lemma typical_center (hz' : p.lo z=σ l) (hb : Basis g l w (orig h hh z) v) :
    (orig h hh x).C v=tc g l w (citizen g h l x) (orig h hh z) v := by
  have ht := hg.orient
  change W h v.1 x v.2=_
  unfold tc
  by_cases h₁ : v∈J g l ×ˢ J g l
  · rw [piecewise_eq_of_mem _ _ _ h₁]
    exact (sub_sub_cancel _ _).symm
  rw [piecewise_eq_of_notMem _ _ _ h₁]
  by_cases h₂ : v∈J g l ×ˢ Strip.band g
  · rw [piecewise_eq_of_mem _ _ _ h₂]
    exact i.Y hx h₂.1 h₂.2
  rw [piecewise_eq_of_notMem _ _ _ h₂]
  by_cases h₃ : v∈E₁ l w ×ˢ (J g l ∪ Strip.band g)
  · rw [piecewise_eq_of_mem _ _ _ h₃]
    exact W_true (i.ctr.early h₃.1.1 hx (h₃.2.elim (fun h => ht.trans_lt h.1) And.left))
  rw [piecewise_eq_of_notMem _ _ _ h₃]
  change _=W h v.1 z v.2
  have hu := hq.trans hz.1
  have hlo (u : v.1<lowerCut g) : W h v.1 x v.2=W h v.1 z v.2 := by
    rw [W_false (i.ctr.stop u hx.1),W_false (j.ctr.stop u hu)]
  have hhi (q : σ l < v.1) (y : v.2∈J g l ∪ Strip.band g) : W h v.1 x v.2=W h v.1 z v.2 := by
    have he : w < v.1 := (lt_or_gt_of_ne gi.neq).resolve_left fun h => h₃ ⟨⟨q,h⟩,y⟩
    exact (W_true (i.ctr.early q hx (y.elim (fun h => ht.trans_lt h.1) And.left))).trans
      ((hb.col y).mpr he).symm
  rcases hj with y|y|y|y
  · rw [W_false (i.ctr.last (ht.trans_lt hx.1) y),W_false (j.ctr.last (ht.trans_lt hu) y)]
  · rcases hi with q|q|q|q
    · exact hlo (q.trans_le ht)
    · exact hlo q.2
    · exact (h₂ ⟨q,y⟩).elim
    exact hhi q (.inr y)
  · rcases hi with q|q|q|q
    · exact hlo (q.trans_le ht)
    · exact hlo q.2
    · exact (h₁ ⟨q,y⟩).elim
    exact hhi q (.inl y)
  have he (q : lowerCut g<v.1) : W h v.1 x v.2=W h v.1 z v.2 := by
    rw [W_true (i.ctr.late q hx y)]
    have hk := j.ctr.P q hz.1 (hq.trans y)
    exact (W_true (of_not_not fun h => y.not_gt (by
      have hh := (hk.mp h).2
      exact hh.trans_eq (show p.lo z=σ l from hz')))).symm
  rcases hi with q|q|q|q
  · exact hlo (q.trans_le ht)
  · exact hlo q.2
  · exact he q.1
  exact he (hq.trans q)

#print axioms typical_center
#print axioms typical_right
end Colouring.Continuum.Residual.Arms.Swap
