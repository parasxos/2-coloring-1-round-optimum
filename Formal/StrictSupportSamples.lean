import StrictSupportEdges

/-! W02. Exterior rows and columns have sampled pairs with full adjacent arms. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open ResetData
include a b c
lemma low_N {P : Pair→Prop} (hp:∀ᵐ v:Pair,P v) :
    ∀ᵐ y:I, y∈J g l \ leftSet g l → ∃ i:I,i∈J g l ∧ P (i,y) ∧
      Ioi (small g)≤ᵐ[volume] outSet h i y := by
  have hd : ∀ᵐ v:Pair,N h v.1 v.2<t g → Ioi (small g)≤ᵐ[volume] outSet h v.1 v.2 := by
    filter_upwards [ae_after (weak_bit c.blocks.meas c.blocks.opt),
      measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (c.blocks.out_flat a))] with v hv hh hn
    filter_upwards [hv,hh] with z hz hz' h
    rw [OneFlat.end_cut a b] at hz'
    exact by_contra fun he => by
      have hw : D _ v.2 z ≤ 1 - t g := hz' h
      linarith only [hn,hw,hz.2 he]
  filter_upwards [left_eq a c,ae_rev (hp.and (hd.and (pair_data a b c)))] with y hy hp h'
  have hu : y∈FC g l := by_contra fun e => h'.2 (hy.symm ▸ (show y∈J g l \ FC g l from ⟨h'.1,e⟩))
  obtain ⟨v,hv,ht,h₀⟩ := sample (child_gap a c.blocks).1 hp
  have hc := center_limit (fun n => (hv n).2) ht a.flat.meas a.flat.alt y
  have he : 1-q g-col (lowerCut g) (σ l) (centralTrace g l) y < t g := by
    rw [hu.2,show (lowerCut g:ℝ)=q g from rfl]
    have hs := c.pos
    change 0<(σ l:ℝ)-(1-t g) at hs
    linarith only [hs]
  obtain ⟨k,hk⟩ := ((hc.const_sub (1-q g)).eventually (gt_mem_nhds he)).exists
  refine ⟨_,hv k,(h₀ k).1,(h₀ k).2.1 ?_⟩
  rw [((h₀ k).2.2 (hv k) h'.1).inc_eq]
  exact hk

lemma low_D (d:Border g l) {P : Pair→Prop} (hp:∀ᵐ v:Pair,P v) :
    ∀ᵐ x:I,x∈J g l \ rightSet g l → ∃ i:I,i∈J g l ∧ P (x,i) ∧
      Ioi (lowerCut g)≤ᵐ[volume] inc h x i := by
  filter_upwards [right_eq a c,ae_fwd (hp.and ((CrossStrip.force a c.blocks c.pure).and
    (supported_out a b c d)))] with x hx hp h'
  have hu : x∈F g l := by_contra fun e => h'.2 (hx.symm ▸ (show x∈J g l \ F g l from ⟨h'.1,e⟩))
  obtain ⟨v,hv,ht,h₀⟩ := sample (child_gap a c.blocks).1 hp
  have hc := out_limit a.flat.meas a.flat.alt (fun n => (hv n).2) ht x
  have he : 1-q g-row (lowerCut g) (σ l) (centralTrace g l) x < q g := by
    rw [hu.2,show (lowerCut g:ℝ)=q g from rfl]
    have hs := c.pos
    change 0<(σ l:ℝ)-(1-t g) at hs
    linarith only [hs,show t g≤q g from a.term.sel.orient]
  have hw : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 (σ l:ℝ)) := (continuous_subtype_val.tendsto _).comp ht
  obtain ⟨k,hk,hk'⟩ := (((hc.const_sub (1-q g)).eventually (gt_mem_nhds he)).and
    (hw.eventually (lt_mem_nhds (sub_lt_self _ (β_pos a c))))).exists
  exact ⟨_,hv k,(h₀ k).1,(h₀ k).2.1 (((h₀ k).2.2 h'.1 ⟨hv k,hk'⟩).trans_lt hk)⟩

#print axioms low_N
#print axioms low_D


end Colouring.Continuum.Residual.Arms

