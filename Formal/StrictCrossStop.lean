module

public import StrictCrossLayer
public import TreeSplitFinal
public import SharpLargeZone

@[expose] public section


/-! R07. A finite uniform prefix ends at a residual with positive full-row measure. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

include a
lemma tail (hl : (l:ℝ)<t g) (hz₀ : rows g l = 0) : Tail g 0 l := by
  have hg := a.flat.meas
  have ha := a.flat.alt
  have hc := core_le a (unitInterval.symm_lt_symm.mpr hl)
  have hp : rows g l < Strip.L g l := by
    rw [hz₀,height_id]; exact add_pos (upos a.term.sel) (show 0<height g l from sub_pos.mpr (unitInterval.symm_lt_symm.mpr hl))
  refine ⟨?_,missing_hole hg ha hc (missing_pos hg hc hp)⟩
  filter_upwards with y _ hy
  filter_upwards with z hz hz'
  rw [add_zero] at hz
  have he : l < outDeg g (z,y) := by
    by_contra! h
    have hs := row_location hg ha (out_support ha (i:=lowerCut g) ⟨hz,hz'⟩ hy h)
    change (z:ℝ)-q g ≤ rows g l at hs
    linarith only [hs,hz₀,hz]
  obtain ⟨w,hw,ht⟩ := cut_low he
  exact ⟨w,hw,fun x hx _ => Bool.le_iff_imp.mp (ha le_rfl le_rfl hx.le) ht⟩


lemma spacing {β:I} (c : Prefix f g h l p) (d : Layer f g h l β) : (β:ℝ)-l=bCut f := by
  obtain ⟨r,hr,hv⟩ := c.blocks.last
  have he : σ l < r := by
    change 1-(l:ℝ) < (r:ℝ)
    linarith only [hr,show 0 < bCut f from a.active.bpos]
  have hw := (Split.joint c a d he hv).lengths a (unitInterval.symm_le_symm.mpr d.low.le)
  change 1-(l:ℝ)-(1-(β:ℝ)) = (r:ℝ)-(1-(l:ℝ)) at hw
  linarith only [hr,hw]

include b
theorem stop (hd : q g - t g ≤ 0.08) (ha : area f=0) :
    ∃ (h : Rule) (l : I) (p : Blocks) (n : ℕ), Prefix f g h l p ∧ 0<n ∧ (l:ℝ) = n*bCut f ∧
      (l:ℝ)<t g ∧ 0<rows g l := by
  by_contra! h
  have hb : 0 < bCut f := a.active.bpos
  have hex : ∀ n : ℕ, ∃ l p h, Prefix f g h l p ∧ (l:ℝ)=((n:ℝ)+1)*bCut f ∧ (l:ℝ)<t g := by
    intro n
    induction n with
    | zero =>
      have c₀ := Base.initial a
      exact ⟨_,_,_,c₀,by simp; rfl,no_equal_prefix a b c₀ hd ha
        (c₀.flat.trans_eq (end_cut a b))⟩
    | succ n ih =>
      obtain ⟨l,p,k,c,h₁,h₂⟩ := ih
      have hz := le_antisymm (h k l p (n+1) c (Nat.succ_pos n) (by push_cast;exact h₁) h₂)
        measureReal_nonneg
      obtain ⟨β,d⟩ := layer a b c hd ha h₂ (tail a h₂ hz)
      have he := spacing a c d
      refine ⟨_,_,_,d.extend c a he,?_,d.low.trans_eq (end_cut a b)⟩
      rw [Nat.cast_succ]
      linarith only [he,h₁]
  obtain ⟨n,hn⟩ := exists_nat_gt (1/bCut f)
  obtain ⟨l,_,_,_,hl,_⟩ := hex n
  exact ((div_lt_iff₀ hb).mp hn).not_ge (by linarith only [hl,l.2.2,hb])

#print axioms stop


end Colouring.Continuum.CrossStrip
