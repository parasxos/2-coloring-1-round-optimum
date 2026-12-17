module

public import TreeStripCube

@[expose] public section


/-! A09. A new layer has the pure decisions on the wing and the cross.
Every unaffected section remains equal to the original optimizer. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian

variable {f g h : Rule} {e X s m l β : I} {p : Blocks}

namespace Layer
variable (c : Layer f g h l β) (b : Prefix f g h l p) (a : Endpoint f g e X s m)
include c b a

theorem wing_ext :
    ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 →
      lowerCut (flipOuter g) < v.2.2 → v.2.2 < lowerCut g →
      (σ β < v.1 ∨ σ β < v.2.1) →
      (extendRule g h l β v = true ↔ σ β < v.1 ∧ v.2.1 < (p.push l β).lo v.1) := by
  have hw : σ β < σ l := unitInterval.symm_lt_symm.mpr c.wider
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [b.wing,c.wing_empty b a,mp.quasiMeasurePreserving.ae (volume.ae_ne (σ l)),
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
  filter_upwards [b.cross,c.cross b a,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (σ l))]
    with v hp he hn hx hi hi' hz
  rw [patch_keep (fun h => hi'.not_gt ((c.gap a).trans h.1.1))
    (fun h => hi'.not_gt h.2.1)]
  rcases lt_or_gt_of_ne hn with hl|hl
  · exact he ⟨hx,hl⟩ hi hi' hz
  exact hp hl hi hi' hz

theorem idle_ext :
    ∀ᵐ v:T, fixed (lowerCut g) β v.1 v.2.1 v.2.2 ∨ v.2.2 < lowerCut (flipOuter g) →
      extendRule g h l β v = g v := by
  have hw : σ β < σ l := unitInterval.symm_lt_symm.mpr c.wider
  have hβ : σ (firstLow f) < σ β := unitInterval.symm_lt_symm.mpr c.low
  filter_upwards [b.idle,b.lower_pin a,b.low_out a,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g))]
    with v hp hl ho hn ht
  have hv : h v = g v := by
    apply hp
    exact ht.imp_left (fun h hc => h ⟨hc.1,hc.2.1,
      hc.2.2.imp hw.trans (Or.imp hw.trans hw.trans)⟩)
  rw [← hv]
  by_cases hi : v.2.1 ∈ Ioo (σ β) (σ l) ∧ v.2.2 ∈ Ioo (lowerCut g) (σ β)
  · have hh : fixed (lowerCut g) β v.1 v.2.1 v.2.2 :=
      ht.resolve_right ((order a).trans hi.2.1).not_gt
    have hx : v.1 < lowerCut g := lt_of_le_of_ne (le_of_not_gt fun he =>
      hh ⟨he,(c.gap a).trans hi.1.1,.inr (.inl hi.1.1)⟩) hn
    apply Bool.eq_iff_iff.mpr
    rw [patch_in hi.1 hi.2]
    exact iff_of_false ((hx.trans (c.gap a)).trans hw).not_gt (hl hx (hβ.trans hi.1.1))
  by_cases hj : v.1 ∈ Ioo (σ β) (σ l) ∧ v.2.1 ∈ Ioo (lowerCut g) (σ β)
  · have hh := ht.resolve_left (fun he => he ⟨(c.gap a).trans hj.1.1,hj.2.1,.inl hj.1.1⟩)
    apply Bool.eq_iff_iff.mpr
    rw [patch_out hj.1 hj.2]
    exact iff_of_false hh.not_gt (ho ((less_cut a).trans hj.2.1) hh)
  exact patch_keep hi hj

theorem reset : SpikeReset f g (extendRule g h l β) := by
  obtain ⟨hm,ho⟩ := c.optimal b a
  refine ⟨hm,ho,?_,?_,?_⟩
  · filter_upwards [c.idle_ext b a] with v hv _ hx _
    exact hv (.inl (fun h => hx.not_gt h.1))
  · filter_upwards [c.idle_ext b a] with v hv _ hx _
    exact hv (.inl (fun h => hx.not_gt h.2.1))
  filter_upwards [c.idle_ext b a] with v hv hx _
  exact hv (.inl (fun h => (hx.trans_le a.firstLow_term.leL).not_gt h.1))

theorem extend (he : (β:ℝ)-l=bCut f) :
    Prefix f g (extendRule g h l β) β (p.push l β) :=
  ⟨c.reset b a,b.blocks.push c.wider he,b.size.trans c.wider.le,c.low.le,c.cube_ext b a,
   c.wing_ext b a,c.cross_ext b a,c.idle_ext b a⟩

#print axioms extend
end Layer
end Colouring.Continuum.Strip
