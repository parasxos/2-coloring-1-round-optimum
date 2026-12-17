module

public import StrictLargeBlock

@[expose] public section


/-! A12. The two disjoint actions on a pure block, with the original trace cutoff. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


variable {d z : I}
variable (c : Prefix f g h l p) (k : Slab p l d r)
def gate (g : Rule) (x y : I) := x∈Strip.band g ∧ upperTrace g x < y

lemma gate.high (u : gate g x y) : lowerCut g < y :=
  (lowerCut_le_upperTrace g (lt_of_le_of_lt (lowerCut (flipOuter g)).2.1 u.1.1)).trans_lt u.2

include a b c
theorem entry : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → h v = true := by
  filter_upwards [c.idle,measurePreserving_snd.quasiMeasurePreserving.ae
    (ae_before (OneFlat.left_pin a b))] with v hv he hx hy
  rw [hv (.inl (fun h => hy.1.2.not_gt h.2.1))]
  obtain ⟨z,_,hz,hz'⟩ := regular_between (show 0≤(0:ℝ) from le_rfl) (tpos a.term.sel)
    (lowerCut (flipOuter g)).2.2 he
  exact Bool.le_iff_imp.mp (a.flat.alt (le_trans (show z≤lowerCut (flipOuter g) from hz.le) hx.le)
    le_rfl le_rfl) ((hz' hz).mpr hy.2)

include k
lemma slab_edge : edge g ≤ d :=
  (unitInterval.symm_le_symm.mpr (c.flat.trans (OneFlat.end_cut a b).le)).trans k.low

lemma bad_first : ∀ᵐ v:T, lowerCut (flipOuter g)<v.1 → v.1<lowerCut g →
    (d<v.2.1 ∨ d<v.2.2) →
    (h v ≠ true ↔ d<v.2.1 ∨ gate g v.1 v.2.1 ∧ d<v.2.2) := by
  have hd := slab_edge a b c k
  have mp : MeasurePreserving (fun v:T => (v.1,v.2.1)) volume volume :=
    measurePreserving_fst.comp volume_preserving_prodAssoc.symm
  filter_upwards [c.idle,c.lower_pin a,Split.exterior (OneFlat.flat a b) hd,
    mp.quasiMeasurePreserving.ae (Terminal.graph_null (upperTrace_mono a.flat.alt).measurable)]
    with v he hp hu hn hx hx' hz
  by_cases hh : d<v.2.1
  · have hh' : σ (firstLow f)<v.2.1 := by rw [OneFlat.end_cut a b];exact hd.trans_lt hh
    exact iff_of_true (hp hx' hh') (.inl hh)
  have hc := hz.resolve_left hh
  rw [he (.inl (fun h => hx'.not_gt h.1)),ne_eq,hu hx' hc]
  exact ⟨fun h => .inr ⟨⟨⟨hx,hx'⟩,lt_of_le_of_ne (le_of_not_gt h) hn.symm⟩,hc⟩,
    fun h => (h.resolve_left hh).1.2.not_gt⟩

lemma high_first : ∀ᵐ v:T, lowerCut g<v.1 → v.1<r →
    lowerCut (flipOuter g)<v.2.1 → v.2.1<r → lowerCut (flipOuter g)<v.2.2 →
    (d<v.1 ∨ d<v.2.1 ∨ d<v.2.2) → (h v ≠ true ↔ d<v.2.1 ∧ v.2.2<d) := by
  have hd := slab_edge a b c k
  have hq := (left_core a.term.sel).trans_le hd
  have mx : MeasurePreserving (Prod.fst : T → I) volume volume := measurePreserving_fst
  have my : MeasurePreserving (fun v:T=>v.2.1) volume volume := measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T=>v.2.2) volume volume := measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [c.cross,c.idle,c.cube,c.wing,mx.quasiMeasurePreserving.ae k.on,
    mx.quasiMeasurePreserving.ae c.blocks.interior,my.quasiMeasurePreserving.ae c.blocks.interior,
    my.quasiMeasurePreserving.ae k.on,my.quasiMeasurePreserving.ae k.clean,
    my.quasiMeasurePreserving.ae (volume.ae_ne d),my.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),mz.quasiMeasurePreserving.ae (OneFlat.upper_fill a b)]
    with v hc hi hh hw h₁ hi₁ hi₂ h₂ hb hn hy hz hu hx hx' ht hy' ht' ho
  rcases lt_or_gt_of_ne hy with he|he
  · refine iff_of_false (fun h => h ?_) fun h => he.not_gt (hq.trans h.1)
    rcases ho with h|h|h
    · exact hc (k.low.trans_lt h) ht he ht'
    · exact (he.not_gt (hq.trans h)).elim
    rw [hi (.inl (fun h => he.not_gt h.2.1))]
    exact hu (hd.trans_lt h) _ he _ ((lowerCut g).2.1.trans_lt hx)
  rcases lt_or_gt_of_ne hz with hz'|hz'
  · have hr : d<v.1 ∨ d<v.2.1 := ho.elim Or.inl (fun h => .inr
      (h.resolve_right (hz'.trans hq).not_gt))
    rw [ne_eq,hw hx he ht' hz' (hr.imp k.low.trans_lt k.low.trans_lt)]
    rcases lt_or_gt_of_ne hn with h|h
    · have h₀ := hr.resolve_right h.not_gt
      rw [(h₁ h₀ hx').1]
      exact iff_of_false (fun hn => hn ⟨k.low.trans_lt h₀,h⟩) (fun hn => h.not_gt hn.1)
    refine iff_of_true ?_ ⟨h,hz'.trans hq⟩
    intro ht
    by_cases h₀ : d<v.1
    · rw [(h₁ h₀ hx').1] at ht
      exact h.not_gt ht.2
    exact h₀ (lt_trans h (lt_trans ht.2 (hi₁ ht.1).2.1))
  rw [hh hx he hz' (ho.imp k.low.trans_lt (Or.imp k.low.trans_lt k.low.trans_lt))]
  rcases lt_or_gt_of_ne hn with h|h
  · refine iff_of_false ?_ (fun hv => h.not_gt hv.1)
    rintro ⟨hl,hh',hv⟩
    have hp := hb hl h
    have hp' := (hi₂ hl).2.1
    exact ho.elim (hh'.trans_le hp).not_gt fun he =>
      he.elim h.not_gt (hv.trans (hp'.trans h)).not_gt
  rw [(h₂ h hy').1,(h₂ h hy').2]
  exact ⟨fun hh => ⟨h,hh.2.2⟩,fun hh => ⟨k.low.trans_lt h,hx',hh.2⟩⟩

#print axioms high_first

end Colouring.Continuum.Large
