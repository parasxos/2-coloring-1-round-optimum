module

public import StrictAnchorGain

@[expose] public section


/-! W00. Exact charge from crossing the first interface at an initial first rank. -/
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

open Hessian (W W_false W_true K F₂ Z kernel)
open ResetData
variable (d:Regime g h l)

include a b c d
theorem cross_right :
    ∀ᵐ v:Pair,v.1∈initial g l → v.2∈leftSet g l →
      K h v.1 v.2=commonK g h v.1 v.2+contract g l v.1 v.2+extraR g l v.2 := by
  have he := arm_reflect a b c d
  filter_upwards [he,measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev he),
    ae_before c.blocks.residual,ae_before (Pins.outer a b c),edges_cash a b c d.phase.toBorder,
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (level_out a c d)),
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_rev (out_region a b c d)),offer a b c d,
    ae_before (weak_bit c.blocks.meas c.blocks.opt)] with v h₁ h₂ hvv hp hh ht hr hb hw hx hy
  obtain ⟨hi,hn⟩ := h₁.2 hx hy
  have ho : MeasurableSet (offerIn g l v.1) := measurableSet_Ioi.diff (specIn_meas a.flat.meas ..)
  have he := mark_delta (d:=1-D h v.1 v.2) (G:=fun z=>rightCost g l z+leftCost g l v.2-K₀ g l)
    (inc_meas c.blocks.meas v.1 v.2) ho (show MeasurableSet (rightSet g l) from H_meas ..)
    (n_int c.blocks.meas v.1) (by
      filter_upwards [h₂,hvv,hp,ht,hr,(hh hx.1 hy.1).2.2.1,zone g l,hw]
        with z hz hvv hp ht hr hu h₀ hw
      constructor
      · intro hm
        have low (h₀:z<lowerCut g) : z∈inc h v.1 v.2 ↔ z∈offerIn g l v.1 :=
          iff_of_false (hp.stop h₀ hx.1.1) (fun h => h₀.not_gt h.1)
        rcases h₀ with h'|h'|h'|h'
        · exact low (h'.trans_le a.term.sel.orient)
        · exact low h'.2
        · have hs := ht ⟨h',hm⟩ hx
          exact iff_of_false (fun e => cut_high a.flat.alt hs hy.1.2
            ((hvv h'.2 hx.1.2 hy.1.2).symm.trans e)) (fun e=>e.2 ⟨h',hs⟩)
        exact iff_of_true (hu h') ⟨hy.1.1.trans (hy.1.2.trans h'),fun e => h'.not_gt e.1.2⟩
      intro hm
      refine ⟨⟨hm.1.1,fun e => (hr hm.1 hx.1 e.2).1 hm⟩,?_,?_,?_⟩
      · rw [(hz.1 hm hx).2,hn,rightCost,leftCost,K₀,Euler.rawK,β,α,height_id,Large.gap,u]
        ring
      · intro h
        linarith only [hw.1 h]
      intro h
      linarith only [hw.2 h])
  rw [←hb hx.1 hy.1,←pay_orig c.blocks.meas,pay,pay,←measureReal_congr hi,←setIntegral_congr_set hi]
  change _+D h v.1 v.2-_*D h v.1 v.2-_-_ = _+D h v.1 v.2-_*D h v.1 v.2-_-_+_
  unfold extraR
  linarith only [he]
#print axioms cross_right


end Colouring.Continuum.Residual.Arms
