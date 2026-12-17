module

public import StrictMatchMargin

@[expose] public section


/-! K07. Extend the free weighted prefix up to the first point admitting a hit. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y z ξ : I} {p : Blocks}

open ResetData
variable (a:Source g r) (c:Fresh g h r l p) (o:WeightedLayer.Stable g r)


variable (hl : (l:ℝ)+(q g-t g)<coreF g r) (ht : Tail g 0 l)
include a c o hl ht
lemma above_hit (hj : lowerCut g<j) (hh : Hit g l j) (hw : j<w) (hw' : w≤σ l)
    (hx : lowerCut g<x) (hy : y<σ l) : g (x,y,w)=true := by
  obtain ⟨i,k,_,hi,_,_,hk,_,_,_,he⟩ :=
    witness a c o hl ht hj hh hy hw hw' (Eventually.of_forall fun _ => trivial)
  exact Bool.le_iff_imp.mp (a.pins.state.alt le_rfl hi.le hk.le) (he _ hx)

lemma hit_bound (hj : lowerCut g<j) (hj' : j<σ l) (hh : Hit g l j) :
    1-coreF g r+slack g r l ≤ (j:ℝ) := by
  by_contra! hn
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hn (show (j:ℝ)<σ l from hj'))
  let w₀ : I := ⟨w,j.2.1.trans hw.le,(lt_min_iff.mp hw').2.le.trans (σ l).2.2⟩
  have hw₀ : w₀ < σ l := (lt_min_iff.mp hw').2
  obtain ⟨i,k,hi,_,hi',hk,hk',hp,ce,hd,_⟩ := witness a c o hl ht hj hh
    (near_edge a hl) (show j<w₀ from hw) hw₀.le (ae_after (earlier c))
  have hd' : 1-(k:ℝ) ≤ D h i k := by
    rw [← length]
    refine len_ae (show Ioi k ≤ᵐ[volume] outSet h i k from ?_)
    filter_upwards [hp,ce.rows,volume.ae_ne (σ l)] with x hx hx' hn h₀
    rcases lt_or_gt_of_ne hn with h|h
    · exact (hx' h).trans (above_hit a c o hl ht hj hh (hk.trans h₀) h.le
        (a.qedge.trans hi) (hk'.trans hw₀))
    exact hx (a.qedge.trans hi) (hj.trans hk) h₀ h
  linarith only [hd,hd',show (k:ℝ)<w from hk',(lt_min_iff.mp hw').1]

omit o hl ht in
lemma no_hit_approach {v:I} (hr : v<σ l) (hn : ∀ j:I, lowerCut g<j → j<v → ¬ Hit g l j) :
    ∀ᵐ j:I, j∈Ioo (lowerCut g) v → ∀ ε:ℝ, 0<ε →
    ∀ P : I → Prop, (∀ᵐ i, P i) →
    ∃ i∈Ioo v (σ l), P i ∧ N h i j < 1-(σ l:ℝ)+ε := by
  filter_upwards [ae_rev (ae_before (Layer.idle_low c))] with j he hj ε hε P hp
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
    exact hy' (Bool.le_iff_imp.mp (a.pins.state.alt h' hi₁.le le_rfl)
      ((hw (h'.trans_lt hx') hi' (hj.2.trans hr)).symm.trans hb))
  exact ⟨i,⟨hi₀,hi'⟩,hp',hn.trans_lt (by change 1-x<_ ; linarith only [hxe])⟩

theorem layer : ∃ β : I, Layer g h r l β := by
  let S := {j:I | lowerCut g<j ∧ j<σ l ∧ Hit g l j}
  let v := sInf S
  obtain ⟨j,hj,hj',hj''⟩ := ht.hole
  have he : j∈S := ⟨hj,hj',hj''⟩
  have h₀ := hit_bound a c o hl ht hj hj' hj''
  let y:I := ⟨1-coreF g r+slack g r l,add_nonneg (sub_nonneg.mpr (show coreF g r≤1 by unfold coreF; linarith only [r.2.1,show t g≤1 from (lowerCut _).2.2]))
    (slack_pos hl).le,h₀.trans j.2.2⟩
  have hs : cEdge g r < v := by
    have hy : cEdge g r<y := by
      change (cEdge g r:ℝ)<1-coreF g r+slack g r l
      rw [a.edge,coreF]
      linarith only [slack_pos hl]
    exact hy.trans_le (le_sInf fun i hi => hit_bound a c o hl ht hi.1 hi.2.1 hi.2.2)
  have hr : v < σ l := (sInf_le he).trans_lt hj'
  refine ⟨σ v,?_,?_,?_,?_⟩
  · rw [← unitInterval.symm_lt_symm,unitInterval.symm_symm]
    exact hr
  · have he : (cEdge g r:ℝ)<v:=hs
    rw [a.edge] at he
    rw [unitInterval.coe_symm_eq,coreF]
    linarith only [he]
  · rw [unitInterval.symm_symm]
    filter_upwards [Layer.idle_low c] with v hv hx hy hz
    rw [hv hx.2 hy.2 hz.2]
    by_contra h
    apply hz.1.not_ge
    apply le_sInf
    intro k hk
    exact le_of_not_gt fun h' => h (above_hit a c o hl ht hk.1 hk.2.2 h' hz.2.le hx.1 hy.2)
  · rw [unitInterval.symm_symm]
    apply no_hit_approach a c hr
    intro k hk hk' h
    exact hk'.not_ge (sInf_le (show k ∈ S from ⟨hk,hk'.trans hr,h⟩))

#print axioms layer


omit hl ht in
theorem next_layer (hu:coreD g/coreK g r<0.30) (he:WeightedLayer.total g ≤ coreD g*(coreK g r-coreD g))
    (hl:max (coreD g) (coreK g r/8+2*coreD g/5)<coreF g r-l)
    (hs:0<billTrace g r l-basePrice g r (σ l)) : ∃ β : I, Layer g h r l β := by
  apply layer a c o _ (force_tail a hu he hl hs)
  linarith only [show q g-t g<coreF g r-l from (max_lt_iff.mp hl).1]

#print axioms next_layer


end Colouring.Continuum.Residual.Arms.Step
