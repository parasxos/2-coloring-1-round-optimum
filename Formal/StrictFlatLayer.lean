module

public import StrictFlatMargin

@[expose] public section


/-! A14. A witness-dependent margin localizes every positive column strictly above the edge. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable (hl : (l:ℝ)+(q g-t g)<t g) (ht : Tail g 0 l)
include a b c hl ht
lemma above_hit (hj : lowerCut g<j) (hh : Hit g l j) (hw : j<w) (hw' : w≤σ l)
    (hx : lowerCut g<x) (hy : y<σ l) : g (x,y,w)=true := by
  obtain ⟨i,k,_,hi,_,_,hk,_,_,_,he⟩ :=
    witness a b c hl ht hj hh hy hw hw' (Eventually.of_forall fun _ => trivial)
  exact Bool.le_iff_imp.mp (a.flat.alt le_rfl hi.le hk.le) (he _ hx)

lemma hit_bound (hj : lowerCut g<j) (hj' : j<σ l) (hh : Hit g l j) :
    1-t g+slack g l ≤ (j:ℝ) := by
  by_contra! hn
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hn (show (j:ℝ)<σ l from hj'))
  let w₀ : I := ⟨w,j.2.1.trans hw.le,(lt_min_iff.mp hw').2.le.trans (σ l).2.2⟩
  have hw₀ : w₀ < σ l := (lt_min_iff.mp hw').2
  obtain ⟨i,k,hi,_,hi',hk,hk',hp,ce,hd,_⟩ := witness a b c hl ht hj hh
    (near_edge a hl) (show j<w₀ from hw) hw₀.le (ae_after (c.earlier a))
  have hd' : 1-(k:ℝ) ≤ D h i k := by
    rw [← length]
    refine len_ae (show Ioi k ≤ᵐ[volume] outSet h i k from ?_)
    filter_upwards [hp,ce.rows,volume.ae_ne (σ l)] with x hx hx' hn h₀
    rcases lt_or_gt_of_ne hn with h|h
    · exact (hx' h).trans (above_hit a b c hl ht hj hh (hk.trans h₀) h.le
        ((left_core a.term.sel).trans hi) (hk'.trans hw₀))
    exact hx ((left_core a.term.sel).trans hi) (hj.trans hk) h₀ h
  linarith only [hd,hd',show (k:ℝ)<w from hk',(lt_min_iff.mp hw').1]

omit b hl ht in
lemma no_hit_approach (hr : r<σ l) (hn : ∀ j:I, lowerCut g<j → j<r → ¬ Hit g l j) :
    ∀ᵐ j:I, j∈Ioo (lowerCut g) r → ∀ ε:ℝ, 0<ε →
    ∀ P : I → Prop, (∀ᵐ i, P i) →
    ∃ i∈Ioo r (σ l), P i ∧ N h i j < 1-(σ l:ℝ)+ε := by
  filter_upwards [ae_rev (ae_before c.residual)] with j he hj ε hε P hp
  have hh : q g < (σ l:ℝ) := hj.1.trans (hj.2.trans hr)
  obtain ⟨x,hx,hx'⟩ := exists_between (max_lt hh (sub_lt_self _ hε))
  obtain ⟨hxq,hxe⟩ := max_lt_iff.mp hx
  let x₀:I := ⟨x,(lowerCut g).2.1.trans hxq.le,hx'.le.trans (σ l).2.2⟩
  have h₀ : ¬ ∀ i:I, lowerCut g < i → i<σ l → g (x₀,i,j)=true :=
    fun h => hn j hj.1 hj.2 ⟨x₀,hxq,hx',h⟩
  push Not at h₀
  obtain ⟨y,_,hy,hy'⟩ := h₀
  obtain ⟨i,hi,hi',he',hp'⟩ := choose_rank (max_lt hr hy) (he.and hp)
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  have hn : N h i j ≤ 1-(x₀:ℝ) := by
    rw [← length]
    refine len_ae (show inc h i j ≤ᵐ[volume] Ioi x₀ from ?_)
    filter_upwards [he'] with w hw hb
    by_contra! hn
    have h' : w ≤ x₀ := le_of_not_gt hn
    exact hy' (Bool.le_iff_imp.mp (a.flat.alt h' hi₁.le le_rfl)
      ((hw (h'.trans_lt hx') hi' (hj.2.trans hr)).symm.trans hb))
  exact ⟨i,⟨hi₀,hi'⟩,hp',hn.trans_lt (by change 1-x<_ ; linarith only [hxe])⟩

theorem layer : ∃ β : I, Layer f g h l β := by
  let S := {j:I | lowerCut g<j ∧ j<σ l ∧ Hit g l j}
  let r := sInf S
  obtain ⟨j,hj,hj',hj''⟩ := ht.hole
  have he : j∈S := ⟨hj,hj',hj''⟩
  have h₀ := hit_bound a b c hl ht hj hj' hj''
  let y:I := ⟨1-t g+slack g l,add_nonneg (sub_nonneg.mpr (lowerCut _).2.2)
    (slack_pos hl).le,h₀.trans j.2.2⟩
  have hs : edge g < r := by
    have hy : edge g<y := lt_add_of_pos_right (1-t g) (slack_pos hl)
    exact hy.trans_le (le_sInf fun i hi => hit_bound a b c hl ht hi.1 hi.2.1 hi.2.2)
  have hr : r < σ l := (sInf_le he).trans_lt hj'
  refine ⟨σ r,?_,?_,?_,?_⟩
  · rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hr
  · rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm,end_cut a b]
    exact hs
  · rw [unitInterval.symm_symm]
    filter_upwards [c.residual] with v hv hx hy hz
    rw [hv hx.2 hy.2 hz.2]
    by_contra h
    apply hz.1.not_ge
    apply le_sInf
    intro k hk
    exact le_of_not_gt fun h' => h (above_hit a b c hl ht hk.1 hk.2.2 h' hz.2.le hx.1 hy.2)
  · rw [unitInterval.symm_symm]
    apply no_hit_approach a c hr
    intro k hk hk' h
    exact hk'.not_ge (sInf_le (show k ∈ S from ⟨hk,hk'.trans hr,h⟩))

#print axioms layer

end Colouring.Continuum.OneFlat
