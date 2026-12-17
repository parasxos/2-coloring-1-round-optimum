module

public import StrictCrossMargin

@[expose] public section


/-! R07. Extract a pure right block ending before q in reflected ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

structure Wide (g h : Rule) (l β : I) : Prop where
  wider : l < β
  low : β < lowerCut g
  cube : ∀ᵐ p:T, p.1 ∈ Ioo (lowerCut g) (σ l) → p.2.1 ∈ Ioo (lowerCut g) (σ l) →
    p.2.2 ∈ Ioo (σ β) (σ l) → h p = true
  approach : ∀ᵐ j, j ∈ Ioo (lowerCut g) (σ β) → ∀ ε:ℝ, 0<ε →
    ∀ P : I → Prop, (∀ᵐ i, P i) →
    ∃ i∈Ioo (σ β) (σ l), P i ∧ N h i j < 1-(σ l:ℝ)+ε

variable (hl : (l:ℝ)<t g) (ht : Tail g 0 l)
variable (ha : area f=0)
include a b c hl ht ha
lemma above_hit (hj : lowerCut g<j) (hh : Hit g l j) (hw : j<w) (hw' : w≤σ l)
    (hx : lowerCut g<x) (hy : y<σ l) : g (x,y,w)=true := by
  obtain ⟨i,k,_,hi,_,_,hk,_,_,_,he⟩ :=
    witness a b c hl ht ha hj hh hy hw hw' (Eventually.of_forall fun _ => trivial)
  exact Bool.le_iff_imp.mp (a.flat.alt le_rfl hi.le hk.le) (he _ hx)

lemma hit_bound (hj : lowerCut g<j) (hj' : j<σ l) (hh : Hit g l j) :
    1-q g+halfDist g l ≤ (j:ℝ) := by
  by_contra! hn
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hn (show (j:ℝ)<σ l from hj'))
  let w₀ : I := ⟨w,j.2.1.trans hw.le,(lt_min_iff.mp hw').2.le.trans (σ l).2.2⟩
  have hw₀ : w₀ < σ l := (lt_min_iff.mp hw').2
  obtain ⟨i,k,hi,_,hi',hk,hk',hp,ce,hd,_⟩ := witness a b c hl ht ha hj hh
    (show edge g < σ l from unitInterval.symm_lt_symm.mpr hl) (show j<w₀ from hw) hw₀.le (ae_after (c.earlier a))
  have hd' : 1-(k:ℝ) ≤ D h i k := by
    rw [← length]
    refine len_ae (show Ioi k ≤ᵐ[volume] outSet h i k from ?_)
    filter_upwards [hp,ce.rows,volume.ae_ne (σ l)] with x hx hx' hn h₀
    rcases lt_or_gt_of_ne hn with h|h
    · exact (hx' h).trans (above_hit a b c hl ht ha hj hh (hk.trans h₀) h.le
        ((left_core a.term.sel).trans hi) (hk'.trans hw₀))
    exact hx ((left_core a.term.sel).trans hi) (hj.trans hk) h₀ h
  linarith only [hd,hd',show (k:ℝ)<w from hk',(lt_min_iff.mp hw').1]

theorem wide : ∃ β : I, Wide g h l β := by
  let S := {j:I | lowerCut g<j ∧ j<σ l ∧ Hit g l j}
  let r := sInf S
  obtain ⟨j,hj,hj',hj''⟩ := ht.hole
  have he : j∈S := ⟨hj,hj',hj''⟩
  have h₀ := hit_bound a b c hl ht ha hj hj' hj''
  let y:I := ⟨1-q g+halfDist g l,add_nonneg (sub_nonneg.mpr (lowerCut _).2.2)
    (halfDist_pos hl).le,h₀.trans j.2.2⟩
  have hs : σ (lowerCut g) < r := by
    have hy : σ (lowerCut g)<y := lt_add_of_pos_right (1-q g) (halfDist_pos hl)
    exact hy.trans_le (le_sInf fun i hi => hit_bound a b c hl ht ha hi.1 hi.2.1 hi.2.2)
  have hr : r < σ l := (sInf_le he).trans_lt hj'
  refine ⟨σ r,?_,?_,?_,?_⟩
  · rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hr
  · rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hs
  · rw [unitInterval.symm_symm]
    filter_upwards [c.residual] with v hv hx hy hz
    rw [hv hx.2 hy.2 hz.2]
    by_contra h
    apply hz.1.not_ge
    apply le_sInf
    intro k hk
    exact le_of_not_gt fun h' => h (above_hit a b c hl ht ha hk.1 hk.2.2 h' hz.2.le hx.1 hy.2)
  · rw [unitInterval.symm_symm]
    apply no_hit_approach a c hr
    intro k hk hk' h
    exact hk'.not_ge (sInf_le (show k ∈ S from ⟨hk,hk'.trans hr,h⟩))

#print axioms wide

end Colouring.Continuum.CrossStrip
