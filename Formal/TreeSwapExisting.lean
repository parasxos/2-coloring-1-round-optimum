module

public import TreeSwapPatch

@[expose] public section


/-! R13 and W06. An ordinary rank in the residual differs from a
last-strip clone only at the indicated patches. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
variable {f g h : Rule} {e X s m l w x z : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

structure Typical (g h : Rule) (l w : I) (p:Blocks) (x:I) (v:Pair) : Prop where
  lft : Shell g h l w p (x,v.1,v.2)
  ctr : Shell g h l w p (v.1,x,v.2)
  rgt : Shell g h l w p (v.1,v.2,x)
  X : x∈J g l → v.1∈J g l → v.2∈Strip.band g → W h x v.1 v.2=incomingTrace g l (x,v.1)
  Y : x∈J g l → v.1∈J g l → v.2∈Strip.band g → W h v.1 x v.2=incomingTrace g l (v.1,x)
  b : x∈J g l → v.1∈Strip.band g → v.2∈Strip.band g → W h x v.1 v.2=bandBit g l x

private lemma indicator_eq {α:Type} {S:Set α} {x:α} {a i j:I}
    (h₀ : h (a,i,j)=true ↔ x∈S) : W h a i j=S.indicator (1:α→ℝ) x := by
  by_cases hx : x∈S
  · rw [indicator_of_mem hx,Pi.one_apply,W_true (h₀.mpr hx)]
  rw [indicator_of_notMem hx,W_false (mt h₀.mp hx)]

include a b c d in
theorem typical (hw : σ l<w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w) :
    ∀ᵐ z:I, ∀ᵐ v:Pair, Typical g h l w p z v := by
  have hs := shell_pins a b c hw hu
  filter_upwards [before hs,amidst hs,after hs,before (A a b c d),amidst (A a b c d),
    before (B a b c d)] with z hl hc hr ha hb hk
  filter_upwards [hl,hc,hr,ha,hb,hk] with v hl hc hr ha hb hk
  exact ⟨hl,hc,hr,fun x y z => indicator_eq (ha x y z),fun x y z => indicator_eq (hb y x z),
    fun x y z => indicator_eq (hk x y z)⟩

variable (hg:Selected g) (hq:lowerCut g<σ l) (hw:σ l<w)
  (hx:x∈J g l) (hz:z∈E₁ l w) {v:Pair} (i:Typical g h l w p x v)
  (j:Typical g h l w p z v) (hi:Zone g l v.1) (hj:Zone g l v.2)
  (gi : Last p l w v.1) (gj : Last p l w v.2) (hh:Measurable h)

private lemma W_iff {a b c d e f:I} (hi : h (a,b,c)≠true ↔ h (d,e,f)≠true) :
    W h a b c=W h d e f := by
  by_cases hv:h (a,b,c)=true
  · rw [W_true hv,W_true ((not_iff_not.mp hi).mp hv)]
  rw [W_false hv,W_false (hi.mp hv)]

include hg hq hw hx hz i j hi hj gi
lemma typical_left :
    (orig h hh x).L v=tl g l (citizen g h l x) (orig h hh z) v := by
  have ht := hg.orient
  change W h x v.1 v.2=_
  unfold tl
  by_cases h₁ : v∈J g l ×ˢ J g l
  · rw [piecewise_eq_of_mem _ _ _ h₁]
    exact (sub_sub_cancel _ _).symm
  rw [piecewise_eq_of_notMem _ _ _ h₁]
  by_cases h₂ : v∈J g l ×ˢ Strip.band g
  · rw [piecewise_eq_of_mem _ _ _ h₂]
    exact i.X hx h₂.1 h₂.2
  rw [piecewise_eq_of_notMem _ _ _ h₂]
  by_cases h₃ : v∈Strip.band g ×ˢ Strip.band g
  · rw [piecewise_eq_of_mem _ _ _ h₃]
    exact i.b hx h₃.1 h₃.2
  rw [piecewise_eq_of_notMem _ _ _ h₃]
  change _=W h z v.1 v.2
  have hu := hq.trans hz.1
  rcases hi with q|q|q|q
  · rw [W_true (i.lft.fill (ht.trans_lt hx.1) q),W_true (j.lft.fill (ht.trans_lt hu) q)]
  · rcases hj with y|y|y|y
    · rw [W_false (i.lft.last q.1 y),W_false (j.lft.last q.1 y)]
    · exact (h₃ ⟨q,y⟩).elim
    · rw [W_true (i.lft.high q.2 y.1),W_true (j.lft.high q.2 y.1)]
    rw [W_true (i.lft.high q.2 (hq.trans y)),W_true (j.lft.high q.2 (hq.trans y))]
  · rcases hj with y|y|y|y
    · rw [W_false (i.lft.last (ht.trans_lt q.1) y),W_false (j.lft.last (ht.trans_lt q.1) y)]
    · exact (h₂ ⟨q,y⟩).elim
    · exact (h₁ ⟨q,y⟩).elim
    rw [W_true (i.lft.late hx.1 q y),W_true (j.lft.late hu q y)]
  have he : w≤p.hi v.1 := by
    rcases lt_or_gt_of_ne gi.neq with h|h
    · exact (gi.base ⟨q,h⟩).2.symm.le
    exact (h.trans (gi.above h).2).le
  have hm (r : lowerCut g<v.2) : W h x v.1 v.2=W h z v.1 v.2 :=
    W_iff (((i.lft.P hx.1 q r).trans (and_iff_right ((hx.2.trans hw).trans_le he))).trans
      ((j.lft.P hu q r).trans (and_iff_right (hz.2.trans_le he))).symm)
  rcases hj with y|y|y|y
  · rw [W_false (i.lft.last (ht.trans_lt (hq.trans q)) y),
      W_false (j.lft.last (ht.trans_lt (hq.trans q)) y)]
  · rw [W_false (i.lft.wing ⟨hx.1,hx.2.trans hw⟩ q y),W_false (j.lft.wing ⟨hu,hz.2⟩ q y)]
  · exact hm y.1
  exact hm (hq.trans y)

#print axioms typical_left
end Colouring.Continuum.Residual.Arms.Swap
