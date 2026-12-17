module

public import SharpLargeInternal

@[expose] public section


/-! A12 §6. Classification of the three active slots on the part of
the residual cube where a pure strip can change the rule. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

abbrev Step (g h : Rule) (l r i : I) (v : T) : Prop :=
  Move g l r v.1 v.2.1 v.2.2 (bits h v) (bits (trial g h r (σ l)) v)
    (bits h (upd l r i v.1,v.2.1,v.2.2)) (bits h (v.1,upd l r i v.2.1,v.2.2))
    (bits h (v.1,v.2.1,upd l r i v.2.2))

abbrev StepG (g h : Rule) (l r i : I) (v : T) : Prop :=
  Move g l r v.1 v.2.1 v.2.2 (bits g v) (bits (trial g h r (σ l)) v)
    (bits g (upd l r i v.1,v.2.1,v.2.2)) (bits g (v.1,upd l r i v.2.1,v.2.2))
    (bits g (v.1,v.2.1,upd l r i v.2.2))

structure Regular (g h : Rule) (l r : I) (v : T) : Prop where
  inside : Inner g l v
  base : h v = g v
  xr : v.1≠r
  yr : v.2.1≠r
  zr : v.2.2≠r
  zq : v.2.2≠lowerCut g
  prior : v.1∈Y l r → g v≠true → lowerCut g<v.2.2 → exc g v.2.1 < height g l
  last : v.2.2∈Y l r → g v≠true → height g l ≤ exc g v.1 ∧ exc g v.2.1 < height g l
  same : v.1∈Y l r → v.2.1∈Y l r → v.2.2∈J g l → ∀ i:I, i∈Y l r → g (i,v.2.1,v.2.2)=g v
  wing : v.2.1∈Y l r → v.2.2∈Strip.band g → g v≠true

include a b c d hr
lemma regular : ∀ᵐ v:T, Inner g l v → Regular g h l r v := by
  have my : MeasurePreserving (fun v:T => v.2.1) volume volume :=
    measurePreserving_fst.comp measurePreserving_snd
  have mz : MeasurePreserving (fun v:T => v.2.2) volume volume :=
    measurePreserving_snd.comp measurePreserving_snd
  filter_upwards [c.residual,measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne r),
    my.quasiMeasurePreserving.ae (volume.ae_ne r),mz.quasiMeasurePreserving.ae (volume.ae_ne r),
    mz.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut g)),prior_guard a b c d hr,
    last_guard a b c d hr,measurePreserving_snd.quasiMeasurePreserving.ae
      (high_rows a b c d hr),wing_empty a b c d hr] with v hv hx hy hz hq hp hl hw he h
  have hb := hv h.1.2 h.2.1.2 h.2.2.2
  exact ⟨h,hb,hx,hy,hz,hq,hp h,hl h,
    fun hx' hy' hz' i hi => hw hy' hz' i _ hi hx',
    fun hy' hz' hh => he h.1 hy' hz' (hb.trans hh)⟩

omit a b c d hr in
lemma upd_out (hx : x<r) : upd l r i x = x :=
  ite_eq_right (show x∉Y l r from fun h => hx.not_gt h.1)

omit a b c d hr in
lemma upd_in (hx : x∈Y l r) (i : I) : upd l r i x = i := ite_eq_left hx

variable {v : T}
omit c in
lemma step_prior (hv : Regular g h l r v) (hy : v.2.1 < r) (hz : v.2.2 < r) :
    ∃ w:I, w<σ l ∧ ∀ i:I, i∈Y l r → w < i → StepG g h l r i v := by
  have hw := hv.inside
  by_cases hx : v.1∈Y l r
  · have hm := in_ring hw a.term.sel.orient (Or.inl hx)
    have ht : trial g h r (σ l) v=true := (target hm hw.1.1).mpr (fun h => hy.not_gt h.1.1)
    obtain ⟨w,hw',he⟩ := first_limit a b d hr (show v.2.1∈Z g r from ⟨hw.2.1.1,hy⟩)
    refine ⟨w,hw',fun i _ hi => ?_⟩
    unfold StepG
    rw [upd_in hx,upd_out hy,upd_out hz,bits_same ((he i hi _ hw.2.2.1).trans ht.symm)]
    by_cases h₀ : g v=true
    · have h₁ := bits_same (ht.trans h₀.symm)
      rw [h₁]
      exact Move.none rfl
    exact Move.prior hx ⟨hw.2.1.1,hy⟩ hz (hv.prior hx h₀)
  have he : v.1 < r := lt_of_le_of_ne (le_of_not_gt fun h => hx ⟨h,hw.1.2⟩) hv.xr
  have hm : v∉ringSet g r (σ l) := fun h =>
    h.2 ⟨⟨h.1.1.1,he⟩,⟨h.1.2.1.1,hy⟩,h.1.2.2.1,hz⟩
  have ht : trial g h r (σ l) v=g v := (ite_eq_right hm).trans hv.base
  refine ⟨r,d.stop hr,fun i _ _ => ?_⟩
  unfold StepG
  rw [upd_out he,upd_out hy,upd_out hz]
  exact Move.none (bits_same ht)

omit c in
lemma step_center (hv : Regular g h l r v) (hy : v.2.1∈Y l r) (hz : v.2.2 < r) :
    ∃ w:I, w<σ l ∧ ∀ i:I, i∈Y l r → w < i →
      (v.2.2∈Strip.band g → g (i,v.2.1,v.2.2)≠true ∧ g (v.1,i,v.2.2)≠true) →
      StepG g h l r i v := by
  have hw := hv.inside
  have hm := in_ring hw a.term.sel.orient (Or.inr (Or.inl hy))
  have ht : trial g h r (σ l) v≠true := fun h => (target hm hw.1.1).mp h ⟨hy,hz⟩
  rcases lt_or_gt_of_ne hv.zq with hξ|hj
  · have hb : v.2.2∈Strip.band g := ⟨hw.2.2.1,hξ⟩
    have hu := hv.wing hy hb
    refine ⟨r,d.stop hr,fun i hi _ hp => ?_⟩
    have hh : g (upd l r i v.1,v.2.1,v.2.2) = g v := by
      by_cases hx : v.1∈Y l r
      · rw [upd_in hx]
        exact (Bool.eq_false_iff.mpr (hp hb).1).trans (Bool.eq_false_iff.mpr hu).symm
      rw [upd,ite_eq_right hx]
    unfold StepG
    rw [upd_in hy,upd_out hz,bits_same hh,bits_same
      ((Bool.eq_false_iff.mpr (hp hb).2).trans (Bool.eq_false_iff.mpr hu).symm)]
    exact Move.none (bits_same ((Bool.eq_false_iff.mpr ht).trans (Bool.eq_false_iff.mpr hu).symm))
  have hz' : v.2.2∈Z g r := ⟨hj,hz⟩
  obtain ⟨w,hw',he⟩ := center_limit a d hr hz' hw.1
  refine ⟨w,hw',fun i hi hi' _ => ?_⟩
  have hh : g (upd l r i v.1,v.2.1,v.2.2) = g v := by
    by_cases hx : v.1∈Y l r
    · rw [upd_in hx];exact hv.same hx hy (d.outside a hr hz') i hi
    rw [upd,ite_eq_right hx]
  have hs : exc g v.2.1 < height g l := by
    rw [exc_off (OneFlat.flat a b) ((d.high hr).trans hy.1).le];exact d.ht
  unfold StepG
  rw [upd_in hy,upd_out hz,bits_same hh,bits_same
    ((Bool.eq_false_iff.mpr (he _ hi')).trans (Bool.eq_false_iff.mpr ht).symm)]
  exact Move.center hw.1 hy hz' hs

end Colouring.Continuum.Large
