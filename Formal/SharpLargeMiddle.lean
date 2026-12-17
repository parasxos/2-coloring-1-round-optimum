module

public import SharpLargeWing

@[expose] public section


/-! A12 §5. Exact independence on the double-Y face.
An excess on the first input fixes the incoming price. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Strip
open Hessian (N)

variable {f g h : Rule} {e X s m l y z ξ i j r x x₀ : I} {p : Blocks}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Prefix f g h l p) (d : Active f g l) (hr : Zone g l r)

include a b
lemma band_pin : ∀ᵐ v : Pair, edge g < v.2 → 0 < exc g v.1 →
    N g v.1 v.2 = 1-q g+exc g v.1 ∧ ∀ x:I, lowerCut g < x → g (x,v.1,v.2)=true := by
  filter_upwards [ae_before (Split.exterior (OneFlat.flat a b) le_rfl)]
    with v hv hy hp
  let S := {z | z<lowerCut g ∧ v.1 < upperTrace g z}
  have hm : MeasurableSet S := measurableSet_Iio.inter
    (measurableSet_lt measurable_const (upperTrace_mono a.flat.alt).measurable.subtype_val)
  have hn : volume S ≠ 0 := by
    intro he
    have hu : exc g v.1=0 := by change volume.real S=0; rw [measureReal_def,he]; rfl
    exact hp.ne' hu
  obtain ⟨z,hz,hz'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hn (ae_restrict_of_ae hv)
  have hh : ∀ x:I, lowerCut g < x → g (x,v.1,v.2)=true := fun x hx =>
    Bool.le_iff_imp.mp (a.flat.alt (hz.1.trans hx).le le_rfl le_rfl) ((hz' hz.1 hy).mpr hz.2)
  refine ⟨?_,hh⟩
  have he : N g v.1 v.2 = volume.real (Ioi (lowerCut g) ∪ S) := by
    apply measureReal_congr
    filter_upwards [hv,volume.ae_ne (lowerCut g)] with x hx hx'
    rcases lt_or_gt_of_ne hx' with h|h
    · exact ⟨fun hb => Or.inr ⟨h,(hx h hy).mp hb⟩,fun hb =>
        (hx h hy).mpr (hb.resolve_left h.not_gt).2⟩
    exact iff_of_true (hh x h) (Or.inl h)
  have hs : Disjoint (Ioi (lowerCut g)) S := disjoint_left.mpr
    (fun _ hx hx' => hx'.1.not_gt hx)
  rw [he,measureReal_union hs hm,ResetData.length]
  rfl

include c d hr
lemma D_same :
    ∀ᵐ j:I, j∈Y l r → ∀ᵐ i:I, i∈Y l r → ∀ᵐ i':I, i'∈Y l r →
      Hessian.D g i j = Hessian.D g i' j := by
  have he := ae_rev (ae_after ((wing_empty a b c d hr).and
    (c.residual.and (OneFlat.low_vanish a b))))
  filter_upwards [ae_fwd (high_rows a b c d hr),he] with j hj hv hj'
  filter_upwards [hv] with i hi hi'
  filter_upwards [hv] with k hk hk'
  apply measureReal_congr
  filter_upwards [hi,hk,hj,volume.ae_ne (small g),volume.ae_ne (lowerCut g)]
    with z hz hz' h₀ hs hq
  rcases lt_or_gt_of_ne hs with h|h
  · have hh := a.term.sel.orient.trans_lt (d.inside a hr hj').1
    exact iff_of_false (hz.2.2 hh h) (hz'.2.2 hh h)
  rcases lt_or_gt_of_ne hq with w|w
  · have hh : z∈Strip.band g := ⟨h,w⟩
    have hw := w.trans (d.short_cut a hr |>.trans (d.stop hr))
    exact iff_of_false (fun hu => hz.1 (d.inside a hr hi') hj' hh
      ((hz.2.1 hi'.2 hj'.2 hw).trans hu)) (fun hu => hz'.1 (d.inside a hr hk') hj' hh
      ((hz'.2.1 hk'.2 hj'.2 hw).trans hu))
  rcases lt_or_ge z (σ l) with hl|hl
  · change g (i,j,z)=true ↔ g (k,j,z)=true
    rw [h₀ hj' ⟨w,hl⟩ i k hi' hk']
  have hh (u:I) (hu : u∈Y l r) : g (u,j,z)=true :=
    Bool.le_iff_imp.mp (a.flat.alt le_rfl le_rfl (hi'.2.le.trans hl))
      (high_ends a b c d hr hu hj'.2 hi')
  exact iff_of_true (hh i hi') (hh k hk')

lemma middle :
    ∀ᵐ x:I, x∈J g l → ∀ᵐ j:I, j∈Y l r → ∀ᵐ i:I, i∈Y l r → ∀ᵐ i':I, i'∈Y l r →
      g (x,i,j) = g (x,i',j) := by
  have hh := a.term.sel.response
  rw [Measure.volume_eq_prod] at hh
  filter_upwards [Measure.ae_ae_of_ae_prod hh,ae_fwd (band_pin a b),
    safe_ae a b c d hr] with x hx he hs hx'
  filter_upwards [ae_rev hx,D_same a b c d hr] with j hj hd hj'
  filter_upwards [hj,he,hd hj'] with i hi hi' hdi hiY
  filter_upwards [hj,he,hdi hiY] with k hk hk' hdk hkY
  rcases lt_or_ge (exc g x) (height g l) with hl|hl
  · exact (hs hx' hl _ _ hiY.2 hj').trans (hs hx' hl _ _ hkY.2 hj').symm
  have hp := d.ht.trans_le hl
  have hu := (hi' ((d.high hr).trans hiY.1) hp).1
  have hv := (hk' ((d.high hr).trans hkY.1) hp).1
  apply Bool.eq_iff_iff.mpr
  rw [hi,hk]
  change N g x i + Hessian.D g i j < 1 ↔ N g x k + Hessian.D g k j < 1
  rw [hu,hv,hdk hkY]

#print axioms band_pin
#print axioms D_same
#print axioms middle
end Colouring.Continuum.Large
