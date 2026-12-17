module

public import SharpLargeSkin

@[expose] public section


/-! A12 §6. Coordinatewise substitution outside the active cube. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r) {v:T}
  (hv : Skin g h l r p v) (hw : ¬Inner g l v) (hi : i ∈ Y l r)

include a d hr hv hw hi
lemma skin_first (he : Skin g h l r p (i,v.2.1,v.2.2)) :
    h (upd l r i v.1,v.2.1,v.2.2)=h v := by
  by_cases hx : v.1∈Y l r
  · rw [upd_in hx]
    rcases lt_or_gt_of_ne hv.zt with hz|hz
    · exact Bool.eq_iff_iff.mpr ((he.low_last hz hi).trans (hv.low_last hz hx).symm)
    rcases lt_or_gt_of_ne hv.yq with hy|hy
    · exact (he.left hi hy hz).trans (hv.left hx hy hz).symm
    have hu := d.inside a hr hi
    have hv' := d.inside a hr hx
    rcases lt_or_gt_of_ne hv.zq with hq|hq
    · have hy' := lt_of_le_of_ne (le_of_not_gt fun h => hw
        ⟨hv',⟨hy,h⟩,hz,hq.trans hv'.1 |>.trans hv'.2⟩) hv.yw.symm
      exact Bool.eq_iff_iff.mpr (iff_of_false
        (fun h => hi.2.not_gt ((he.wing hu.1 hy ⟨hz,hq⟩ (.inr hy')).mp h).1)
        (fun h => hx.2.not_gt ((hv.wing hv'.1 hy ⟨hz,hq⟩ (.inr hy')).mp h).1))
    have ht : σ l < v.2.1 ∨ σ l < v.2.2 := by
      by_contra! h
      exact hw ⟨hv',⟨hy,lt_of_le_of_ne h.1 hv.yw⟩,hz,lt_of_le_of_ne h.2 hv.zw⟩
    refine Bool.eq_iff_iff.mpr (not_iff_not.mp ?_)
    exact (he.cube hu.1 hy hq (.inr ht)).trans ((Iff.intro
      (fun h => ⟨h.1,hx.2.trans (hv.block h.1).2,h.2.2⟩)
      (fun h => ⟨h.1,hi.2.trans (hv.block h.1).2,h.2.2⟩)).trans
        (hv.cube hv'.1 hy hq (.inr ht)).symm)
  rw [upd,ite_eq_right hx]

lemma skin_center (hb : σ l < v.1 → σ l ≤ p.lo v.1) (he : Skin g h l r p (v.1,i,v.2.2)) :
    h (v.1,upd l r i v.2.1,v.2.2)=h v := by
  by_cases hy : v.2.1∈Y l r
  · rw [upd_in hy]
    by_cases h₀ : v.1 < lowerCut g ∨ v.2.2 < small g
    · exact Bool.eq_iff_iff.mpr (iff_of_false (he.low_center hi h₀) (hv.low_center hy h₀))
    push Not at h₀
    have hx := lt_of_le_of_ne h₀.1 hv.xq.symm
    have hz := lt_of_le_of_ne h₀.2 hv.zt.symm
    have hu := d.inside a hr hi
    have hv' := d.inside a hr hy
    rcases lt_or_gt_of_ne hv.zq with hq|hq
    · have hx' := lt_of_le_of_ne (le_of_not_gt fun h => hw
        ⟨⟨hx,h⟩,hv',hz,(hq.trans hv'.1).trans hv'.2⟩) hv.xw.symm
      have hb := hb hx'
      exact ((he.wing hx hu.1 ⟨hz,hq⟩ (.inl hx')).mpr ⟨hx',hi.2.trans_le hb⟩).trans
        ((hv.wing hx hv'.1 ⟨hz,hq⟩ (.inl hx')).mpr ⟨hx',hy.2.trans_le hb⟩).symm
    have ht : σ l < v.1 ∨ σ l < v.2.2 := by
      by_contra! h
      exact hw ⟨⟨hx,lt_of_le_of_ne h.1 hv.xw⟩,hv',hz,lt_of_le_of_ne h.2 hv.zw⟩
    have ht' : σ l < v.1 ∨ σ l < i ∨ σ l < v.2.2 := ht.imp_right Or.inr
    have ht'' : σ l < v.1 ∨ σ l < v.2.1 ∨ σ l < v.2.2 := ht.imp_right Or.inr
    exact (of_not_not fun h => hi.2.not_gt ((he.cube hx hu.1 hq ht').mp h).1).trans
      (of_not_not fun h => hy.2.not_gt ((hv.cube hx hv'.1 hq ht'').mp h).1).symm
  rw [upd,ite_eq_right hy]

lemma skin_last (he : Skin g h l r p (v.1,v.2.1,i)) :
    h (v.1,v.2.1,upd l r i v.2.2)=h v := by
  by_cases hz : v.2.2∈Y l r
  · rw [upd_in hz]
    rcases lt_or_gt_of_ne hv.xq with hx|hx
    · exact Bool.eq_iff_iff.mpr ((he.low_first hx hi).trans (hv.low_first hx hz).symm)
    rcases lt_or_gt_of_ne hv.yq with hy|hy
    · exact (he.right hi hy hx).trans (hv.right hz hy hx).symm
    have hu := d.inside a hr hi
    have hv' := d.inside a hr hz
    have ht : σ l < v.1 ∨ σ l < v.2.1 := by
      by_contra! h
      exact hw ⟨⟨hx,lt_of_le_of_ne h.1 hv.xw⟩,⟨hy,lt_of_le_of_ne h.2 hv.yw⟩,
        a.term.sel.orient.trans_lt hv'.1,hv'.2⟩
    refine Bool.eq_iff_iff.mpr (not_iff_not.mp ?_)
    exact (he.cube hx hy hu.1 (ht.imp_right Or.inl)).trans ((Iff.intro
      (fun h => ⟨h.1,h.2.1,hz.2.trans_le (hv.block h.1).1⟩)
      (fun h => ⟨h.1,h.2.1,hi.2.trans_le (hv.block h.1).1⟩)).trans
        (hv.cube hx hy hv'.1 (ht.imp_right Or.inl)).symm)
  rw [upd,ite_eq_right hz]

#print axioms skin_last
end Colouring.Continuum.Large
