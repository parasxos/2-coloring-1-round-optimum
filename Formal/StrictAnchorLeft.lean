module

public import StrictAnchorGain

@[expose] public section


/-! W00. Exact charge from crossing the first interface at an initial second rank. -/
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
theorem cross_left :
    ∀ᵐ v:Pair,v.1∈rightSet g l → v.2∈initial g l →
      K h v.1 v.2=commonK g h v.1 v.2+contract g l v.1 v.2+extraL g l v.1 := by
  have he := arm_reflect a b c d
  filter_upwards [he,measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd he),
    ae_after c.blocks.residual,ae_after (Pins.outer a b c),ae_after (A_zero_of a b c d.phase.toBorder),
    edges_cash a b c d.phase.toBorder,
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (level_in a c d)),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_fwd (in_region a b c d)),offer a b c d,
    ae_after (weak_bit c.blocks.meas c.blocks.opt)] with v h₁ h₂ hvv hp ha hh ht hr hb hw hx hy
  obtain ⟨hi,hn⟩ := h₁.1 hx hy
  have ho : MeasurableSet (offerOut g l v.2) := measurableSet_Ioi.diff (specOut_meas a.flat.meas ..)
  have he := mark_delta (d:=1-N h v.1 v.2) (G:=fun z=>rightCost g l v.1+leftCost g l z-K₀ g l)
    (out_meas c.blocks.meas v.1 v.2) ho (show MeasurableSet (leftSet g l) from H_meas ..)
    (d_int c.blocks.meas v.2) (by
      filter_upwards [h₂,hvv,hp,ha,ht,hr,(hh hx.1 hy.1).2.2.2,zone g l,hw]
        with z hz hvv hp ha ht hr hu h₀ hw
      constructor
      · intro hm
        rcases h₀ with h'|h'|h'|h'
        · exact iff_of_false (hp.last (a.term.sel.orient.trans_lt hy.1.1) h')
            (fun h => (h'.trans_le a.term.sel.orient).not_gt h.1)
        · exact iff_of_false (ha hx.1 (d.phase.sb hy) h') (fun h => h'.2.not_gt h.1)
        · have hs := ht hy ⟨h',hm⟩
          exact iff_of_false (fun e => cut_high (flipOuter_alt a.flat.alt) (x:=z) (y:=v.2)
            hs hx.1.2 ((hvv hx.1.2 hy.1.2 h'.2).symm.trans e)) (fun e=>e.2 ⟨h',hs⟩)
        exact iff_of_true (hu h') ⟨hy.1.1.trans (hy.1.2.trans h'),fun e => h'.not_gt e.1.2⟩
      intro hm
      refine ⟨⟨hm.1.1,fun e => (hr hy.1 hm.1 e.2).2 hm⟩,?_,?_,?_⟩
      · rw [(hz.2 hy hm).2,hn,rightCost,leftCost,K₀,Euler.rawK,β,α,height_id,Large.gap,u]
        ring
      · intro h
        linarith only [hw.1 h]
      intro h
      linarith only [hw.2 h])
  rw [←hb hx.1 hy.1,←pay_orig c.blocks.meas,pay,pay,←measureReal_congr hi,←setIntegral_congr_set hi]
  change N h v.1 v.2+_-N h v.1 v.2*_-_-_ = N h v.1 v.2+_-N h v.1 v.2*_-_-_+_
  unfold extraL
  linarith only [he]
#print axioms cross_left


end Colouring.Continuum.Residual.Arms
