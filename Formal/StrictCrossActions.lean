module

public import StrictCrossSupport

@[expose] public section


/-! R07. The two complemented actions agree with the pure strip throughout the residual ring. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large OneFlat ResetData
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)

variable {β : I} (ha : area f=0) (d : Wide g h l β) (hl : (l:ℝ)<t g)
open Strip.Layer
include a b c ha d hl

lemma ring_action :
    ∀ᵐ v : T, v.1 ∈ tailSet g (σ l) → v.2.1 ∈ tailSet g (σ l) → v.2.2 ∈ tailSet g (σ l) →
      (σ β<v.1 ∨ σ β<v.2.1 ∨ σ β<v.2.2) →
      (extendRule g h l β v ≠ true ↔ σ β<v.2.1 ∧ v.2.2<σ β ∨ gate g v.1 v.2.1 ∧ σ β<v.2.2) := by
  have hq := gap a d
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [support a c ha d,c.idle,low_stop a c ha,low_full a ha,
    d.cube,wing_empty a c ha d,cross a b c ha d hl,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    measurePreserving_fst.quasiMeasurePreserving.ae (pins a ha),
    my.quasiMeasurePreserving.ae (volume.ae_ne (σ β)),
    my.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (σ β)),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))]
    with v hs hi hp hf hc hw he hx h₁ hy hyn hz hzn hv₁ hv₂ hv₃ ht
  rcases lt_or_gt_of_ne hyn with hyq|hyq
  · have hh : extendRule g h l β v = h v := by
      by_contra hb
      exact hyq.not_gt (hs hb).2.1.1
    rw [hh]
    refine iff_of_false (fun h => h ?_) (fun h => h.elim
      (fun h => hyq.not_gt (hq.trans h.1)) (fun h => hyq.not_gt h.1.high))
    rcases ht with hb|hb|hb
    · exact he ⟨hb,hv₁.2⟩ hv₂.1 hyq hv₃.1
    · exact (hyq.not_gt (hq.trans hb)).elim
    rw [hi (.inl (fun h => hyq.not_gt h.2.1))]
    exact hf hyq (hq.trans hb)
  rcases lt_or_gt_of_ne hx with hxq|hxq
  · have hh : extendRule g h l β v = h v := by
      by_contra hb
      exact hxq.not_gt (hs hb).1.1
    rw [hh]
    refine iff_of_true (hp hxq hyq) ?_
    rcases lt_or_gt_of_ne hz with h|h
    · exact .inl ⟨(ht.resolve_left (hxq.trans hq).not_gt).resolve_right h.not_gt,h⟩
    exact .inr ⟨⟨⟨hv₁.1,hxq⟩,(h₁ hxq).2.trans_lt hyq⟩,h⟩
  rw [or_iff_left (fun h => hxq.not_gt h.1.1.2)]
  rcases lt_or_gt_of_ne hz with h|h
  · rcases lt_or_gt_of_ne hy with hh|hh
    · have h₀ := ht.resolve_right fun he => he.elim hh.not_gt h.not_gt
      exact iff_of_false (fun hb => hb ((patch_out ⟨h₀,hv₁.2⟩ ⟨hyq,hh⟩).mpr hv₃.1))
        (fun h => hh.not_gt h.1)
    refine iff_of_true ?_ ⟨hh,h⟩
    rcases lt_or_gt_of_ne hzn with hj|hj
    · rw [patch_keep (fun h => hj.not_gt h.2.1) (fun h => hh.not_gt h.2.2)]
      exact hw ⟨hxq,hv₁.2⟩ ⟨hh,hv₂.2⟩ hv₃.1 hj
    rw [ne_eq,patch_in ⟨hh,hv₂.2⟩ ⟨hj,h⟩]
    exact hv₁.2.not_gt
  refine iff_of_false (fun hb => hb ?_) (fun hh => h.not_gt hh.2)
  by_cases hu : v.1∈Ioo (σ β) (σ l) ∧ v.2.1∈Ioo (lowerCut g) (σ β)
  · exact (patch_out hu.1 hu.2).mpr hv₃.1
  rw [patch_keep (fun h' => h.not_gt h'.2.2) hu]
  exact hc ⟨hxq,hv₁.2⟩ ⟨hyq,hv₂.2⟩ ⟨h,hv₃.2⟩

#print axioms ring_action


end Colouring.Continuum.CrossStrip
