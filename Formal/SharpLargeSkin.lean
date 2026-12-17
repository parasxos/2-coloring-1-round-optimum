module

public import SharpLargeSequence
public import LargeDiff

@[expose] public section


/-! A12 §6. The prescribed values outside the high interior are
independent of the precise substituted rank in the new interval. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

structure Skin (g h : Rule) (l r : I) (p : Blocks) (v:T) : Prop where
  xq : v.1 ≠ lowerCut g
  yq : v.2.1 ≠ lowerCut g
  zq : v.2.2 ≠ lowerCut g
  zt : v.2.2 ≠ small g
  xw : v.1 ≠ σ l
  yw : v.2.1 ≠ σ l
  zw : v.2.2 ≠ σ l
  block : σ l < v.2.1 → σ l ≤ p.lo v.2.1 ∧ σ l < p.hi v.2.1
  low_first : v.1 < lowerCut g → v.2.2∈Y l r → (h v = true ↔ v.2.1 < upperTrace g v.1)
  low_last : v.2.2 < small g → v.1∈Y l r → (h v = true ↔ v.2.1 < upperTrace (flipOuter g) v.2.2)
  low_center : v.2.1∈Y l r → v.1 < lowerCut g ∨ v.2.2 < small g → h v ≠ true
  left : v.1∈Y l r → v.2.1 < lowerCut g → small g < v.2.2 → h v=true
  right : v.2.2∈Y l r → v.2.1 < lowerCut g → lowerCut g < v.1 → h v=true
  cube : lowerCut g < v.1 → lowerCut g < v.2.1 → lowerCut g < v.2.2 →
    (σ l < v.1 ∨ σ l < v.2.1 ∨ σ l < v.2.2) →
    (h v ≠ true ↔ σ l < v.2.1 ∧ v.1 < p.hi v.2.1 ∧ v.2.2 < p.lo v.2.1)
  wing : lowerCut g < v.1 → lowerCut g < v.2.1 → v.2.2 ∈ Strip.band g →
    (σ l < v.1 ∨ σ l < v.2.1) →
    (h v = true ↔ σ l < v.1 ∧ v.2.1 < p.lo v.1)

include a b c d hr
lemma skin : ∀ᵐ v:T, Skin g h l r p v := by
  have mp : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  have hh := c.lower_pin a
  rw [OneFlat.end_cut a b] at hh
  have ht := d.high hr
  have hx := OneFlat.flat a b
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae
      ((volume.ae_ne (lowerCut g)).and (volume.ae_ne (σ l))),
    mp.quasiMeasurePreserving.ae ((volume.ae_ne (lowerCut g)).and ((volume.ae_ne (σ l)).and
      ((volume.ae_ne (small g)).and c.blocks.interior))),
    mz.quasiMeasurePreserving.ae ((volume.ae_ne (lowerCut g)).and ((volume.ae_ne (σ l)).and
      ((volume.ae_ne (small g)).and (OneFlat.upper_fill a b)))),
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),c.cube,c.wing,c.idle,Split.exterior hx ht.le,
    reverse_outer.quasiMeasurePreserving.ae (Split.exterior hx.flip ht.le),
    cross a b c d hr,OneFlat.low_fill a b,hh] with v hx' hy hz hn hc hw hi hl hu he hf hh
  refine ⟨hx'.1,hy.1,hz.1,hz.2.2.1,hx'.2,hy.2.1,hz.2.1,fun h => ?_,?_,?_,?_,?_,?_,hc,
    fun x y z => hw x y z.1 z.2⟩
  · have hb := hy.2.2.2 h
    exact ⟨hb.1,h.trans hb.2.2.1⟩
  · intro h h'
    rw [hi (.inl (fun u => h.not_gt u.1))]
    exact hl h h'.1
  · intro h h'
    rw [hi (.inr h)]
    exact hu h h'.1
  · intro h h'
    rcases h' with h'|h'
    · exact hh h' (ht.trans h.1)
    rw [hi (.inr h')]
    intro he
    have hu : v.2.1 ≤ upperTrace (flipOuter g) v.2.2 :=
      (threshold_of_bit hx.flip.alt (show flipOuter g (v.2.2,v.2.1,v.1)=true from he)).trans
        (threshold_le_upperTrace _ _ (lt_of_le_of_ne v.1.2.2 hn))
    exact (ht.trans h.1).not_ge (hu.trans ((show upperTrace (flipOuter g) v.2.2 ≤ σ (lowerCut g)
      from hx.cap' _ h').trans (unitInterval.symm_le_symm.mpr hx.leL)))
  · intro h h' h''
    rcases lt_or_gt_of_ne hy.2.2.1 with h₀|h₀
    · rw [hi (.inl (fun u => h'.not_gt u.2.1))]
      exact hf (hx.leL.trans_lt (d.inside a hr h).1) h₀
    exact he h ⟨h₀,h'⟩ h''
  · intro h h' h''
    rw [hi (.inl (fun u => h'.not_gt u.2.1))]
    exact hz.2.2.2 (ht.trans h.1) _ h' _ ((lowerCut g).2.1.trans_lt h'')

#print axioms skin
end Colouring.Continuum.Large
