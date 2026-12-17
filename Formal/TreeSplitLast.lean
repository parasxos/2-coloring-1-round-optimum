module

public import TreeSplitSections

@[expose] public section


/-! A09. The final block of an arbitrary pure prefix satisfies the
local section identities before any further split. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

theorem Prefix.last_block (b : Prefix f g h l p) (a : Endpoint f g e X s m)
    {r : I} (_hr : (r:ℝ)=1-(l:ℝ)+bCut f)
    (hr' : ∀ᵐ i, σ l < i → i < r → p.lo i = σ l ∧ p.hi i = r) :
    Split.Block g h r (σ l) := by
  have hq := Split.gap a (unitInterval.symm_le_symm.mpr b.flat)
  have ht := Layer.order a
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mr : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  refine ⟨b.meas,?_,?_,?_,?_⟩
  · filter_upwards [b.cube,mp.quasiMeasurePreserving.ae hr'] with v hv hy hx hi hj
    by_contra hb
    obtain ⟨h₁,_,h₂⟩ := (hv hx hi.1 (hq.trans hj.1) (.inr (.inr hj.1))).mp hb
    rw [(hy h₁ hi.2).1] at h₂
    exact hj.1.not_gt h₂
  · filter_upwards [b.cube,b.wing,b.cross,measurePreserving_fst.quasiMeasurePreserving.ae hr',
      mp.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
      mr.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))] with v hc hw he hf hn hm hi hj hz
    rcases lt_or_gt_of_ne hn with hy|hy
    · exact he hi.1 hj.1 hy hz
    rcases lt_or_gt_of_ne hm with hl|hl
    · apply (hw (hq.trans hi.1) hy hz hl (.inl hi.1)).mpr
      exact ⟨hi.1,hj.2.trans_eq (hf hi.1 hi.2).1.symm⟩
    by_contra hb
    exact hj.2.not_gt ((hc (hq.trans hi.1) hy hl (.inl hi.1)).mp hb).1
  · filter_upwards [b.cube,b.wing,b.low_out a,measurePreserving_fst.quasiMeasurePreserving.ae hr',
      mp.quasiMeasurePreserving.ae hr',mr.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
      mr.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter g))),
      mr.quasiMeasurePreserving.ae (volume.ae_ne (σ l))] with v hc hw he hf hh hn hm hs hi hj
    have hx := hq.trans hi.1
    have hy := hq.trans hj.1
    rcases lt_or_gt_of_ne hn with hl|hl
    · refine iff_of_false ?_ (hl.trans hq).not_gt
      rcases lt_or_gt_of_ne hm with h₀|h₀
      · exact he ((Layer.less_cut a).trans hy) h₀
      rw [hw hx hy h₀ hl (.inl hi.1),(hf hi.1 hi.2).1]
      exact fun h => hj.1.not_gt h.2
    have heq := hc hx hy hl (.inl hi.1)
    rw [(hh hj.1 hj.2).1,(hh hj.1 hj.2).2] at heq
    refine ⟨fun hb => lt_of_le_of_ne (le_of_not_gt fun h' => heq.mpr ⟨hj.1,hi.2,h'⟩ hb) hs.symm,
      fun h' => ?_⟩
    by_contra hb
    exact h'.not_gt (heq.mp hb).2.2
  filter_upwards [b.idle] with v hv he
  exact hv (he.imp_left fun h h' => h.not_gt h'.1)

#print axioms Prefix.last_block
end Colouring.Continuum.Strip
