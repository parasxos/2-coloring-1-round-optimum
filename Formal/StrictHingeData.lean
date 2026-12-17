module

public import StrictWideFinal
public import StrictTie

@[expose] public section


/-! W05. The anchor ranks below both cuts rule out every tie in the residual and its interfaces. -/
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

abbrev cRank (g:Rule) (l:I) := height g l+Large.gap g
abbrev initial (g:Rule) (l:I) := H g l (cRank g l)
def U (g:Rule) (l:I) := β g l*cols g l-A₀ g l
def V (g:Rule) (l:I) := α g l*rows g l-B₀ g l
structure Regime (g h: Rule) (l:I) : Prop where
  phase : Phase g h l (height g l+Large.gap g)
  levels : ∀ᵐ x:I,x∈initial g l → P₀ g l x=cols g l ∧ kLength g l x=rows g l

include a b c
theorem strict_block : ∀ᵐ v:T,v.1∈J g l → v.2.1∈J g l ∪ Strip.band g →
    v.2.2∈J g l ∪ Strip.band g →
    (h v=true ↔ N h v.1 v.2.1+D h v.2.1 v.2.2<1) := by
  have hh := c.blocks.meas
  filter_upwards [at_first (ae_before (Pins.outer a b c)),measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_after (Pins.outer a b c)),tie_identity hh (Split.best hh c.blocks.opt),
    weak_bit hh c.blocks.opt] with v hv ho he hw hx _ hz
  have hu : N h v.1 v.2.1+D h v.2.1 v.2.2≠1 := by
    intro ht
    obtain ⟨z,_,hz',hp,hq,hr⟩ := regular_between (show 0≤(0:ℝ) from le_rfl) (tpos a.term.sel)
      (small g).2.2 (hv.and (ho.and (he ht)))
    have h₁ : prior h v z ≠ true := hp.stop (show z<lowerCut g from
      (show z<small g from hz').trans_le a.term.sel.orient) hx.1
    have h₂ : after h v z ≠ true := hq.last (hz.elim (fun h => a.term.sel.orient.trans_lt h.1)
      And.left) hz'
    norm_num [bit,h₁,h₂] at hr
  exact ⟨fun h => lt_of_le_of_ne (hw.1 h) hu, fun h => by_contra fun e => h.not_ge (hw.2 e)⟩

#print axioms strict_block


end Colouring.Continuum.Residual.Arms
