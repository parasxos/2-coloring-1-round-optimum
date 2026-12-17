module

public import SharpJointUnits

@[expose] public section


/-! W15T, W16O and W16R. Apply the corrected displacement theorem to
the original residual representative, before any deletion or reset. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem forward_scale (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Scale g (residual g l) l r (rightWidth g l+y g l+z g) (leftWidth g l+y g l)
      (leftWidth g l-z g) (rightWidth g l) (projR g l) (costA g l) (costB g l)
      (1-leftWidth g l-rightWidth g l) := by
  obtain ⟨hl,hu,hz⟩:=shifted a b c hr
  have hc : dil g l*(r:ℝ)=y g l+z g := by rw [dil,div_mul_eq_mul_div,hr,cRank,add_div]
  obtain ⟨hA,hB⟩:=rise_lengths a b c hp hr
  exact ⟨upos a.term.sel,sub_pos.mpr (child_gap a c.blocks).1,hc,
    by linarith only [hc,hl],by linarith only [hc,hu],hl,hu,hA,hB,rfl,
    by linarith only [hz,hl,hu]⟩

theorem reverse_scale (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Scale g (flipOuter (residual g l)) l r (leftWidth g l+y g l) (rightWidth g l+y g l+z g)
      (rightWidth g l) (leftWidth g l-z g) (projL g l) (costB g l) (costA g l)
      (1-leftWidth g l-rightWidth g l) := by
  have v:=forward_scale a b c hp hr
  refine ⟨v.up,v.lp,v.c,v.right,v.left,v.right',v.left',v.dual,v.area,rfl,?_⟩
  change dil g l*(1+(r:ℝ)-t (residual g l)-q (residual g l))=_
  linarith only [v.width]

set_option maxHeartbeats 600000 in
theorem forward_test (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (v:forwardCaps g l) (d:Ready (residual g l) r) :
    Test f g (residual g l) l r false (pLeft g l/dil g l) := by
  have w:=forward_scale a b c hp hr
  have he:=parameters a b c
  have hw:=(width_caps a b c).1
  have hP:0≤pLeft g l/dil g l := div_nonneg
    (add_nonneg (by linarith only [he.left_bound]) (div_nonneg (add_nonneg he.gb
      (mul_nonneg he.zp.le he.cp.le)) (by linarith only [he.fmin]))) w.dp.le
  have ht:=(transport_at a b c hp hr).terminal (d.with_width hP hw)
  rw [length_a f h l w.up] at ht
  obtain ⟨_,hb,hc⟩:=w.displaced ht
  unfold pLeft at hc
  rw [show rightWidth g l+y g l+z g-(leftWidth g l+y g l)=
    rightWidth g l+z g-leftWidth g l by ring] at hc
  have hξ:projR g l-(rightWidth g l+z g-leftWidth g l) ≤ 0.07 := by
    linarith only [v.shift.column,v.small]
  have pay:=he.forward_pay hb hξ hc
  obtain ⟨hx,hy⟩:=w.factors false (pLeft g l)
  simp only [Bool.false_eq_true,ite_false,add_zero] at hx hy
  rw [show leftWidth g l-z g+(leftWidth g l+y g l)-pLeft g l+
      (z g+0.4*(y g l+z g))=Localize.Joint.Y (leftWidth g l) (y g l+z g)
      (costB g l) (z g) (leftWidth g l-z g) by unfold pLeft Localize.Joint.Y;ring] at hy
  apply w.test false hw (forward_gap a b c hr v) d _ _ hx hy
  rw [←second_normal]
  exact pay

set_option maxHeartbeats 600000 in
theorem reverse_test (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (v:reverseCaps g l) (d:Ready (flipOuter (residual g l)) r) :
    Test f g (flipOuter (residual g l)) l r true (pRight g l/dil g l) := by
  have w:=reverse_scale a b c hp hr
  have he:=parameters a b c
  have hw:=(width_caps a b c).2
  have hP:0≤pRight g l/dil g l := div_nonneg
    (add_nonneg (by linarith only [he.beta_lower]) (div_nonneg he.ga he.jp.le)) w.dp.le
  have ht:=(transport_at a b c hp hr).terminal_flip (d.with_width hP hw)
  rw [length_a f h l w.up] at ht
  obtain ⟨hb,hj,hc⟩:=w.displaced ht
  unfold pRight at hc
  rw [show leftWidth g l+y g l-(rightWidth g l+y g l+z g)=
    leftWidth g l-z g-rightWidth g l by ring] at hc
  have hξ:projL g l-(leftWidth g l-z g-rightWidth g l) ≤ 0.07 := by
    linarith only [v.shift.column,v.small]
  have pay:=he.reverse_pay hb hj hξ hc
  obtain ⟨hx,hy⟩:=w.factors true (pRight g l)
  simp only [ite_true,add_zero] at hx hy
  rw [show rightWidth g l+(rightWidth g l+y g l+z g)-pRight g l=
    rightWidth g l-costA g l/rightWidth g l by unfold pRight;ring] at hy
  apply w.test true hw (reverse_gap a b c hr v) d _ _ hx hy
  rw [←second_normal]
  exact pay

theorem either_test (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0) :
    Test f g (residual g l) l r false (pLeft g l/dil g l) ∨
    Test f g (flipOuter (residual g l)) l r true (pRight g l/dil g l) := by
  rcases ready a b c hp hr hn with ⟨v,d⟩|⟨v,d⟩
  · exact .inl (forward_test a b c hp hr v d)
  exact .inr (reverse_test a b c hp hr v d)

#print axioms forward_test
#print axioms reverse_test
#print axioms either_test
end Colouring.Continuum.Residual.Arms.Swap
