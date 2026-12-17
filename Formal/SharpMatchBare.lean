module

public import SharpMatchWing

@[expose] public section


/-! K07. Extend the pure actions after the ordered comparison. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Step
open ZPlateau Strip Large Colouring.Tree
variable {g h: Rule} {r l i d w x y: I} {p: Blocks}
variable (a:Source g r)
open Hessian (N D)
variable {β:I}
namespace Layer
variable (b:Fresh g h r l p) (c:Layer g h r l β)
include a b c
open Strip.Layer (extendRule patch_keep patch_in patch_out)


omit a in
lemma from_right :
    ∀ᵐ v : T, lowerCut g < v.1 → v.2.1 ∈ Ioo (lowerCut g) (σ l) →
      lowerCut g < v.2.2 → (σ l < v.1 ∨ σ β < v.2.2) → h v = true := by
  have mp : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.cube,c.cube,measurePreserving_fst.quasiMeasurePreserving.ae
    (volume.ae_ne (σ l)),mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v hp hc h₁ h₂ hx hi hj ht
  have he : σ l < v.1 ∨ σ l < v.2.2 → h v = true := by
    intro hh
    by_contra hb
    exact hi.2.not_gt ((hp hx hi.1 hj (hh.imp_right Or.inr)).mp hb).1
  rcases lt_or_gt_of_ne h₁ with hv|hv
  · rcases lt_or_gt_of_ne h₂ with hw|hw
    · exact hc ⟨hx,hv⟩ hi ⟨ht.resolve_left hv.not_gt,hw⟩
    exact he (.inr hw)
  exact he (.inl hv)



theorem cube_ext :
    ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 → lowerCut g < v.2.2 →
      (σ β < v.1 ∨ σ β < v.2.1 ∨ σ β < v.2.2) →
      (extendRule g h l β v ≠ true ↔
        σ β < v.2.1 ∧ v.1 < (p.push l β).hi v.2.1 ∧ v.2.2 < (p.push l β).lo v.2.1) := by
  have hw : σ β < σ l := unitInterval.symm_lt_symm.mpr c.wider
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mr : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [b.cube,c.from_right b,mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l)),
    mp.quasiMeasurePreserving.ae (volume.ae_ne (σ β)),mr.quasiMeasurePreserving.ae
    (volume.ae_ne (σ β)),measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v hp hr h₁ h₂ h₃ h₄ hx hi hj ht
  rcases lt_or_gt_of_ne h₁ with hl|hl
  · simp only [Blocks.push,ite_eq_right hl.not_gt]
    rcases lt_or_gt_of_ne h₂ with hy|hy
    · refine iff_of_false ?_ (fun h => hy.not_gt h.1)
      rw [ne_eq,not_not]
      by_cases hY : v.1 ∈ Ioo (σ β) (σ l)
      · exact (patch_out hY ⟨hi,hy⟩).mpr (a.pins.order.trans hj)
      rw [patch_keep (fun h => hy.not_gt h.1.1) (fun h => hY h.1)]
      apply hr hx ⟨hi,hl⟩ hj
      rcases ht with hh|hh
      · exact .inl (lt_of_le_of_ne (le_of_not_gt fun he => hY ⟨hh,he⟩) h₄.symm)
      exact .inr (hh.resolve_left hy.not_gt)
    rcases lt_or_gt_of_ne h₃ with hz|hz
    · rw [ne_eq,patch_in ⟨hy,hl⟩ ⟨hj,hz⟩,not_lt]
      exact ⟨fun h => ⟨hy,lt_of_le_of_ne h h₄,hz⟩,fun h => h.2.1.le⟩
    refine iff_of_false ?_ (fun h => hz.not_gt h.2.2)
    rw [ne_eq,not_not]
    rw [patch_keep (fun h => hz.not_gt h.2.2) (fun h => hy.not_gt h.2.2)]
    exact hr hx ⟨hi,hl⟩ hj (.inr hz)
  rw [patch_keep (fun h => hl.not_gt h.1.2) (fun h => (hw.trans hl).not_gt h.2.2),
    hp hx hi hj (.inr (.inl hl))]
  simp only [Blocks.push,hl,ite_true,hw.trans hl,true_and]

theorem wing_ext :
    ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 →
      lowerCut (flipOuter g) < v.2.2 → v.2.2 < lowerCut g →
      (σ β < v.1 ∨ σ β < v.2.1) →
      (extendRule g h l β v = true ↔ σ β < v.1 ∧ v.2.1 < (p.push l β).lo v.1) := by
  have hw : σ β < σ l := unitInterval.symm_lt_symm.mpr c.wider
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [b.wing,wing_empty a b c,mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l)),
    mp.quasiMeasurePreserving.ae (volume.ae_ne (σ β)),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v hp he h₁ h₂ h₃ hx hi hz hz' ht
  have hn : ¬ (v.2.1 ∈ Ioo (σ β) (σ l) ∧ v.2.2 ∈ Ioo (lowerCut g) (σ β)) :=
    fun h => hz'.not_gt h.2.1
  rcases lt_or_gt_of_ne h₃ with hl|hl
  · simp only [Blocks.push,ite_eq_right hl.not_gt]
    rcases lt_or_gt_of_ne h₂ with hy|hy
    · have hY := ht.resolve_right hy.not_gt
      exact iff_of_true ((patch_out ⟨hY,hl⟩ ⟨hi,hy⟩).mpr hz) ⟨hY,hy⟩
    rw [patch_keep hn (fun h => hy.not_gt h.2.2)]
    refine iff_of_false ?_ (fun h => hy.not_gt h.2)
    rcases lt_or_gt_of_ne h₁ with hw'|hw'
    · exact he ⟨hx,hl⟩ ⟨hy,hw'⟩ hz hz'
    exact fun hb => hl.not_gt ((hp hx hi hz hz' (.inr hw')).mp hb).1
  rw [patch_keep hn (fun h => hl.not_gt h.1.2),hp hx hi hz hz' (.inl hl)]
  simp only [Blocks.push,hl,ite_true,hw.trans hl,true_and]

theorem cross_ext :
    ∀ᵐ v:T, σ β < v.1 → lowerCut (flipOuter g) < v.2.1 → v.2.1 < lowerCut g →
      lowerCut (flipOuter g) < v.2.2 → extendRule g h l β v = true := by
  filter_upwards [b.cross,cross a b c,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v hp he hn hx hi hi' hz
  rw [patch_keep (fun h => hi'.not_gt ((a.qedge.trans (c.gap a)).trans h.1.1))
    (fun h => hi'.not_gt h.2.1)]
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact he ⟨hx,hl⟩ hi hi' hz
  exact hp hl hi hi' hz

theorem idle_ext :
    ∀ᵐ v:T, fixed (lowerCut g) β v.1 v.2.1 v.2.2 ∨ v.2.2 < lowerCut (flipOuter g) →
      extendRule g h l β v = g v := by
  have hw : σ β < σ l := unitInterval.symm_lt_symm.mpr c.wider
  have hβ := c.gap a
  filter_upwards [b.idle,cut_cap a,a.pins.last,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))]
    with v hp hl ho hn ht
  have hv : h v = g v := by
    apply hp
    exact ht.imp_left (fun h hc => h ⟨hc.1,hc.2.1,
      hc.2.2.imp hw.trans (Or.imp hw.trans hw.trans)⟩)
  rw [← hv]
  by_cases hi : v.2.1 ∈ Ioo (σ β) (σ l) ∧ v.2.2 ∈ Ioo (lowerCut g) (σ β)
  · have hh : fixed (lowerCut g) β v.1 v.2.1 v.2.2 :=
      ht.resolve_right (a.pins.order.trans hi.2.1).not_gt
    have hx : v.1 < lowerCut g := lt_of_le_of_ne (le_of_not_gt fun he =>
      hh ⟨he,(a.qedge.trans (c.gap a)).trans hi.1.1,.inr (.inl hi.1.1)⟩) hn
    apply Bool.eq_iff_iff.mpr
    rw [patch_in hi.1 hi.2,hv]
    exact iff_of_false ((hx.trans (a.qedge.trans (c.gap a))).trans hw).not_gt (hl hx (hβ.trans hi.1.1))
  by_cases hj : v.1 ∈ Ioo (σ β) (σ l) ∧ v.2.1 ∈ Ioo (lowerCut g) (σ β)
  · have hh := ht.resolve_left (fun he => he ⟨(a.qedge.trans (c.gap a)).trans hj.1.1,hj.2.1,.inl hj.1.1⟩)
    apply Bool.eq_iff_iff.mpr
    rw [patch_out hj.1 hj.2,hv]
    exact iff_of_false hh.not_gt (fun he => (a.pins.order.trans hj.2.1).not_gt ((ho hh).mp he).1)
  exact patch_keep hi hj

omit c in
theorem bare (_o:WeightedLayer.Stable g r) (t:Layer g h r l β)
    (hval:Measurable (extendRule g h l β) ∧ WeightedLayer.Guard g (extendRule g h l β) ∧
      WeightedLayer.value (extendRule g h l β) r=WeightedLayer.value g r) :
    Bare g (extendRule g h l β) r β (p.push l β) :=
  ⟨t.low.le,hval.1,hval.2.1,hval.2.2,cube_ext a b t,wing_ext a b t,cross_ext a b t,idle_ext a b t⟩

#print axioms bare
end Layer
end Colouring.Continuum.Residual.Arms.Step
