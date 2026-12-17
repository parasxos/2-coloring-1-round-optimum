module

public import StrictResetSplit
public import SharpStripHigh

@[expose] public section


/-! A09. An inactive column forces all residual first coordinates in the terminal slab. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian ResetData
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}


namespace Split
variable (c : Split g l r) (z : Zone f g l) (a : Endpoint f g e X s m)
    (b : Prefix f g h l p) {k : I} (hk : σ (firstLow f)<k) (hk' : k<σ l)
    (hn : ¬ Active g l r k)
include c z a b hk hk' hn

theorem saturated : ∀ᵐ v:Pair, r<v.1 → v.1<σ l → r<v.2 → v.2<σ l →
    ∀ᵐ x:I, lowerCut g<x → x<σ l → g (x,v.1,v.2)=true := by
  have mp : MeasurePreserving (Prod.snd:Pair → I) volume volume := measurePreserving_snd
  filter_upwards [b.entries a z,b.cover a z,ae_after (weak_response b.meas b.opt),
    mp.quasiMeasurePreserving.ae (ae_fwd (b.high_cap a))] with v he hc hr hD hi hi' hj hj'
  have h₁ := (c.high z).trans hi
  have h₂ := (c.high z).trans hj
  have e := he (c.start.trans_lt hi) hi' h₂ hj'
  have hh : 1-q g-0.008 ≤ N h v.1 v.2 := hc h₁ hi' h₂ hj' (fun x hx =>
    c.safe v.2 hj hj' x hx v.1 h₁ hi')
  have hd : D h v.1 v.2 ≤ 1-(k:ℝ) := by
    rw [← length]
    refine len_ae (show outSet h v.1 v.2 ≤ᵐ[volume] Ioi k from ?_)
    filter_upwards [e.zeros,e.rows,hD,hr,volume.ae_ne k,volume.ae_ne (lowerCut g),
      volume.ae_ne (lowerCut (flipOuter g))] with y hy hy' hyD hyr hyk hyq hyt hb
    rcases lt_or_gt_of_ne hyk with hyk|hyk
    · exfalso
      rcases lt_or_gt_of_ne hyq with hyq|hyq
      · rcases lt_or_gt_of_ne hyt with hyt|hyt
        · exact hy hyt hb
        have h₃ : 1-q g<(v.2:ℝ) :=
          lt_trans (sub_lt_sub_left z.less 1) (show 1-t g<(v.2:ℝ) from c.start.trans_lt hj)
        have h₄ := hyD h₃ hyt hyq
        have h₅ : N h v.1 v.2+D h v.2 y ≤ 1 := by
          have h₅ := hyr.1 hb
          simp only [zero_div,sub_zero] at h₅
          exact h₅
        linarith only [h₄,h₅,z.clean,hh]
      exact hn ⟨v.1,h₁,hi',v.2,hj,hj',Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl hyk.le)
        ((hy' (hyk.trans hk')).symm.trans hb)⟩
    exact hyk
  have hd' := e.full (hd.trans_lt (by linarith only [show 1-(firstLow f:ℝ)<(k:ℝ) from hk]))
  filter_upwards [hd',e.same] with x hx hx' hxq hxl
  exact (hx' hxl).symm.trans (hx hxq)

theorem final_rows : ∀ᵐ j:I, r<j → j<σ l →
    ∀ x:I, lowerCut g<x → ∀ y:I, y<σ l → g (x,y,j)=true := by
  filter_upwards [ae_rev (c.saturated z a b hk hk' hn)] with j he hj hj' x hx y hy
  obtain ⟨i,hi,hi',h₀⟩ := choose_rank (max_lt c.stop hy) he
  obtain ⟨hi₀,hi₁⟩ := max_lt_iff.mp hi
  obtain ⟨w,hw,hw',hw''⟩ := choose_rank (lt_min hx ((c.high z).trans c.stop))
    (h₀ hi₀ hi' hj hj')
  obtain ⟨hw₀,hw₁⟩ := lt_min_iff.mp hw'
  exact Bool.le_iff_imp.mp (a.flat.alt hw₀.le hi₁.le le_rfl) (hw'' hw hw₁)

theorem cube : ∀ᵐ v:T, v.1∈Ioo (lowerCut g) (σ l) → v.2.1∈Ioo (lowerCut g) (σ l) →
    v.2.2 ∈ Ioo r (σ l) → h v=true := by
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.residual,mp.quasiMeasurePreserving.ae (c.final_rows z a b hk hk' hn)]
    with v he hr hx hy hj
  rw [he hx.2 hy.2 hj.2]
  exact hr hj.1 hj.2 v.1 hx.1 v.2.1 hy.2

end Split
#print axioms Split.cube

end Colouring.Continuum.Strip
