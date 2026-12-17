module

public import SharpLargeSubstitute
public import TreeSplitMerged

@[expose] public section


/-! A12 §6. The trial realizes an additional pure strip.
Width is left free until the adjacent-block comparison. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

include a b c d hr
lemma extra_center :
    ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 → lowerCut g < v.2.2 →
    (r < v.1 ∨ r < v.2.1 ∨ r < v.2.2) →
    (trial g h r (σ l) v ≠ true ↔
      r < v.2.1 ∧ v.1 < (p.push l (σ r)).hi v.2.1 ∧ v.2.2 < (p.push l (σ r)).lo v.2.1) := by
  filter_upwards [skin a b c d hr,trial_outer a b c d hr] with v hv ho hx hy hz ht
  by_cases hh : Inner g l v
  · have hm := in_ring hh a.term.sel.orient
      (ht.imp (fun h => ⟨h,hh.1.2⟩) (Or.imp (fun h => ⟨h,hh.2.1.2⟩) (fun h => ⟨h,hh.2.2.2⟩)))
    simp only [ne_eq,target hm hx,not_not,Blocks.push,hh.2.1.2.not_gt,ite_false,
      hh.1.2,true_and,unitInterval.symm_symm]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hh.2.1.2⟩,h.2⟩⟩
  have he : σ l < v.1 ∨ σ l < v.2.1 ∨ σ l < v.2.2 := by
    by_contra! h
    exact hh ⟨⟨hx,lt_of_le_of_ne h.1 hv.xw⟩,⟨hy,lt_of_le_of_ne h.2.1 hv.yw⟩,
      a.term.sel.orient.trans_lt hz,lt_of_le_of_ne h.2.2 hv.zw⟩
  rw [ho hh,hv.cube hx hy hz he]
  by_cases hw : σ l < v.2.1
  · simp only [Blocks.push,hw,ite_true,(d.stop hr).trans hw,true_and]
  simp only [Blocks.push,hw,ite_false,false_and,unitInterval.symm_symm,false_iff]
  exact fun h => he.elim h.2.1.not_gt (Or.rec hw (h.2.2.trans (d.stop hr)).not_gt)

lemma extra_wing :
    ∀ᵐ v : T, lowerCut g < v.1 → lowerCut g < v.2.1 → small g < v.2.2 → v.2.2 < lowerCut g →
    (r < v.1 ∨ r < v.2.1) →
    (trial g h r (σ l) v = true ↔ r < v.1 ∧ v.2.1 < (p.push l (σ r)).lo v.1) := by
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  filter_upwards [skin a b c d hr,trial_outer a b c d hr,mp.quasiMeasurePreserving.ae
    (volume.ae_ne r)] with v hv ho hn hx hy hz hz' ht
  have hw := (d.short_cut a hr).trans (d.stop hr)
  by_cases hh : Inner g l v
  · have hm := in_ring hh a.term.sel.orient
      (ht.imp (fun h => ⟨h,hh.1.2⟩) (fun h => .inl ⟨h,hh.2.1.2⟩))
    simp only [target hm hx,Blocks.push,hh.1.2.not_gt,ite_false,unitInterval.symm_symm,
      hz'.trans (d.short_cut a hr),and_true]
    exact ⟨fun h => have he : ¬r<v.2.1 := fun u => h ⟨u,hh.2.1.2⟩
                    ⟨ht.resolve_right he,lt_of_le_of_ne (le_of_not_gt he) hn⟩,
      fun h k => h.2.not_gt k.1⟩
  have he : σ l < v.1 ∨ σ l < v.2.1 := by
    by_contra! h
    exact hh ⟨⟨hx,lt_of_le_of_ne h.1 hv.xw⟩,⟨hy,lt_of_le_of_ne h.2 hv.yw⟩,hz,hz'.trans hw⟩
  rw [ho hh,hv.wing hx hy ⟨hz,hz'⟩ he]
  by_cases h : σ l < v.1
  · simp only [Blocks.push,h,ite_true,(d.stop hr).trans h,true_and]
  simp only [Blocks.push,h,ite_false,false_and,unitInterval.symm_symm,false_iff]
  exact fun k => (he.resolve_left h).not_gt (k.2.trans (d.stop hr))

lemma extra_cross :
    ∀ᵐ v : T, r < v.1 → small g < v.2.1 → v.2.1 < lowerCut g →
      small g < v.2.2 → trial g h r (σ l) v = true := by
  filter_upwards [skin a b c d hr,trial_outer a b c d hr,c.cross] with v hv ho he hx hy hy' hz
  rw [ho (fun h => hy'.not_gt h.2.1.1)]
  rcases lt_or_gt_of_ne hv.xw with hw|hw
  · exact hv.left ⟨hx,hw⟩ hy' hz
  exact he hw hy hy' hz

lemma extra_idle :
    ∀ᵐ v : T, fixed (lowerCut g) (σ r) v.1 v.2.1 v.2.2 ∨ v.2.2 < small g →
    trial g h r (σ l) v = g v := by
  filter_upwards [trial_outer a b c d hr,c.idle,regular a b c d hr] with v ho hi hn ht
  simp only [fixed,unitInterval.symm_symm] at ht
  have hw := d.stop hr
  have he : h v = g v := hi (ht.imp_left (fun h hc => h ⟨hc.1,hc.2.1,
    hc.2.2.imp hw.trans (Or.imp hw.trans hw.trans)⟩))
  by_cases hh : Inner g l v
  · have hf := ht.resolve_right hh.2.2.1.not_gt
    have hm : v ∉ ringSet g r (σ l) := by
      intro hk
      apply hk.2
      have hh' : ¬(r<v.1 ∨ r<v.2.1 ∨ r<v.2.2) := fun h => hf ⟨hh.1.1,hh.2.1.1,h⟩
      push Not at hh'
      exact ⟨⟨hk.1.1.1,lt_of_le_of_ne hh'.1 (hn hh).xr⟩,⟨hk.1.2.1.1,lt_of_le_of_ne hh'.2.1 (hn hh).yr⟩,
        hk.1.2.2.1,lt_of_le_of_ne hh'.2.2 (hn hh).zr⟩
    exact (ite_eq_right hm).trans he
  exact (ho hh).trans he

#print axioms extra_center
#print axioms extra_wing
end Colouring.Continuum.Large
