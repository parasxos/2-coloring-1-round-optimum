module

public import TreeSwapOuter

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {A B:Tables} {T:Plan}

include a b c d
set_option maxHeartbeats 850000 in
lemma score_delta (hw:(w:ℝ)=1-(l:ℝ)+bCut f) (hw':σ l<w)
    (hu : ∀ᵐ i,σ l < i → i < w → p.lo i=σ l ∧ p.hi i=w)
    (ht:Valid g l T) (ha:∀ᵐ v:Pair,Basis g l w A v) (hb:∀ᵐ v:Pair,Change g l w T A B v) :
    B.score h-A.score h=payoff g h l T+bonus g l T-bound f g l := by
  rw [score_parts c.blocks.meas ht hb,core_sum a b c d hw hw' ht ha hb,
    link_sum a b c d hw hw' ht ha hb,xx_sum a b c d hw ha,
    outside_sum a b c hw hw' hu ha,off_sum a c hw hw' ht ha hb,
    bonus,bound,height_id,cRank]
  ring

theorem guest_trial : payoff g h l (guest g l)+bonus g l (guest g l) ≤ bound f g l := by
  obtain ⟨w,hw,hl⟩ := c.blocks.blocks.last
  have hw' : σ l < w := by
    change 1-(l:ℝ)<(w:ℝ)
    linarith only [hw,show 0<bCut f from a.active.bpos]
  have ho := Split.best c.blocks.meas c.blocks.opt
  obtain ⟨z,hz,hz',h₀,h₁⟩ := choose_rank hw' ((basis a b c hw' hl).and (orig_score c.blocks.meas ho))
  have hg := visitor a b c d
  let A := orig h c.blocks.meas z
  let B := build hg A w
  have ha : ∀ᵐ v:Pair,Basis g l w A v := h₀ ⟨hz,hz'⟩
  have hb : ∀ᵐ v:Pair,Change g l w (guest g l) A B v := by
    filter_upwards [ha] with v hv
    exact changes a.term.sel (child_gap a c.blocks).1 hv rfl rfl rfl
  have hv := score_delta a b c d hw hw' hl hg ha hb
  have ht : B.score h ≤ A.score h := (Stripe.score_top c.blocks.meas ho B.left B.center B.right).trans_eq h₁.symm
  exact sub_nonpos.mp (hv ▸ sub_nonpos.mpr ht : payoff _ _ _ _ + bonus _ _ _ - bound _ _ _ ≤ 0)

theorem resident : ∀ᵐ x:I,x∈J g l → action g h l x + bonus g l (citizen g h l x)=bound f g l := by
  obtain ⟨w,hw,hl⟩ := c.blocks.blocks.last
  have hw' : σ l < w := by
    change 1-(l:ℝ)<(w:ℝ)
    linarith only [hw,show 0<bCut f from a.active.bpos]
  have ho := Split.best c.blocks.meas c.blocks.opt
  have hs := orig_score c.blocks.meas ho
  have ht := typical a b c d hw' hl
  have hq := (child_gap a c.blocks).1
  obtain ⟨z,hz,hz',h₀,h₁,h₂,h₃⟩ := choose_rank hw'
    ((basis a b c hw' hl).and (ht.and (hs.and hl)))
  have hz₀ : z∈E₁ l w := ⟨hz,hz'⟩
  have ha := h₀ hz₀
  have hlast := geometry a c hw' hl
  filter_upwards [citizens a b c d,ht,hs] with x hx hxt hxs hm
  have hb : ∀ᵐ v:Pair,Change g l w (citizen g h l x) (orig h c.blocks.meas z)
      (orig h c.blocks.meas x) v := by
    filter_upwards [ha,hxt,h₁,measurePreserving_fst.quasiMeasurePreserving.ae (zone g l),
      measurePreserving_snd.quasiMeasurePreserving.ae (zone g l),
      measurePreserving_fst.quasiMeasurePreserving.ae hlast,
      measurePreserving_snd.quasiMeasurePreserving.ae hlast] with v hv i j hi hj gi gj
    exact changes a.term.sel hq hv
      (typical_left a.term.sel hq hw' hm hz₀ i j hi hj gi c.blocks.meas)
      (typical_center a.term.sel hq hm hz₀ i j hi hj gi c.blocks.meas (h₃ hz hz').1 hv)
      (typical_right a.term.sel hq hw' hm hz₀ i j hi hj gi gj c.blocks.meas)
  have he := score_delta a b c d hw hw' hl (hx hm) ha hb
  rw [h₂,hxs,sub_self] at he
  exact sub_eq_zero.mp he.symm

#print axioms score_delta
#print axioms guest_trial
#print axioms resident
end Colouring.Continuum.Residual.Arms.Swap
