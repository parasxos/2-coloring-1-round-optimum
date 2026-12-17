module

public import StrictLargeFlip

@[expose] public section


/-! A12. Resets leave every adjacent product with a low input fixed, even when the changed window itself has no low input. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


variable (c : Prefix f g h l p)
include a b c
private lemma frame : ∀ᵐ v : T,
    (h v ≠ g v → lowerCut g<v.1 ∧ lowerCut g<v.2.1 ∧ lowerCut (flipOuter g)<v.2.2) ∧
    (v.1<lowerCut (flipOuter g) → lowerCut g<v.2.1 → g v ≠ true ∧ h v ≠ true) ∧
    (lowerCut (flipOuter g)<v.2.1 → v.2.2<lowerCut (flipOuter g) → g v ≠ true ∧ h v ≠ true) ∧
    v.1 ≠ lowerCut (flipOuter g) ∧ v.2.2 ≠ lowerCut (flipOuter g) := by
  filter_upwards [c.idle,OneFlat.left_pin a b,OneFlat.low_vanish a b,
    measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter g))),
    measurePreserving_snd.quasiMeasurePreserving.ae
      (measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (lowerCut (flipOuter g))))]
    with v he hp hz hn hn'
  refine ⟨?_,?_,?_,hn,hn'⟩
  · intro h'
    have hh := not_not.mp (show ¬ fixed (lowerCut g) l v.1 v.2.1 v.2.2 from
      fun ht => h' (he (.inl ht)))
    exact ⟨hh.1,hh.2.1,lt_of_le_of_ne (le_of_not_gt fun h => h' (he (.inr h))) hn'.symm⟩
  · intro hl hi
    rw [he (.inl (fun h => (hl.trans_le a.term.sel.orient).not_gt h.1))]
    suffices g v ≠ true from ⟨this,this⟩
    rw [ne_eq,hp hl,upper_after_cut a.flat.alt
      (show upperCut g < (v.2.1:ℝ) by rw [a.upper,a.pin,← a.q_eq];exact hi)]
    exact not_lt.mpr v.2.2.2.2
  · intro hi hl
    rw [he (.inr hl)]
    exact ⟨hz hi hl,hz hi hl⟩

theorem preserved_low :
    let r := lowerCut (flipOuter g)
    let G := retained (event g) r
    let H := retained (event h) r
    (event g \ G =ᵐ[volume] event h \ H) ∧
    (both (event g) \ both G =ᵐ[volume] both (event h) \ both H) := by
  let r := lowerCut (flipOuter g)
  let G := retained (event g) r
  let H := retained (event h) r
  have hq : r ≤ lowerCut g := a.term.sel.orient
  have hm : event g \ G =ᵐ[volume] event h \ H := by
    filter_upwards [frame a b c] with v hv
    by_cases he : h v = g v
    · simp [G,H,retained,event,he]
    obtain ⟨hx,hy,hz⟩ := hv.1 he
    have hh : v ∈ hcube (Ioc r 1) :=
      ⟨⟨hq.trans_lt hx,v.1.2.2⟩,⟨hq.trans_lt hy,v.2.1.2.2⟩,hz,v.2.2.2.2⟩
    exact iff_of_false (fun h => h.2 ⟨h.1,hh⟩) (fun h => h.2 ⟨h.1,hh⟩)
  have he : both (event g) \ both G =ᵐ[volume] both (event h) \ both H := by
    have ml : MeasurePreserving Tree.left volume volume := measurePreserving_snd.comp rot_pres
    filter_upwards [ml.quasiMeasurePreserving.ae (frame a b c),
      measurePreserving_snd.quasiMeasurePreserving.ae (frame a b c)] with v hl hr
    by_cases hi : v ∈ Ioc r 1 ×ˢ hcube (Ioc r 1)
    · have h₁ : Tree.left v ∈ hcube (Ioc r 1) := ⟨hi.1,hi.2.1,hi.2.2.1⟩
      exact iff_of_false (fun h => h.2 ⟨⟨h.1.1,h₁⟩,h.1.2,hi.2⟩)
        (fun h => h.2 ⟨⟨h.1.1,h₁⟩,h.1.2,hi.2⟩)
    by_cases hl' : h (Tree.left v) = g (Tree.left v)
    · by_cases hr' : h v.2 = g v.2
      · simp [both,event,G,H,retained,hl',hr']
      obtain ⟨hx,hy,hz⟩ := hr.1 hr'
      have h₁ : v.1 < r := lt_of_le_of_ne (le_of_not_gt fun he =>
        hi ⟨⟨he,v.1.2.2⟩,⟨hq.trans_lt hx,v.2.1.2.2⟩,⟨hq.trans_lt hy,v.2.2.1.2.2⟩,hz,v.2.2.2.2.2⟩)
        hl.2.2.2.1
      obtain ⟨h₁,h₂⟩ := hl.2.1 h₁ hx
      exact iff_of_false (fun h => h₁ h.1.1) (fun h => h₂ h.1.1)
    obtain ⟨hx,hy,hz⟩ := hl.1 hl'
    have h₁ : v.2.2.2 < r := lt_of_le_of_ne (le_of_not_gt fun he =>
      hi ⟨⟨hq.trans_lt hx,v.1.2.2⟩,⟨hq.trans_lt hy,v.2.1.2.2⟩,⟨hz,v.2.2.1.2.2⟩,he,v.2.2.2.2.2⟩)
      hr.2.2.2.2
    obtain ⟨h₁,h₂⟩ := hr.2.2.1 hz h₁
    exact iff_of_false (fun h => h₁ h.1.2) (fun h => h₂ h.1.2)
  exact ⟨hm,he⟩

theorem same_retained :
    let r := lowerCut (flipOuter g)
    M (retained (event g) r)-J (retained (event g) r) =
    M (retained (event h) r)-J (retained (event h) r) := by
  let r := lowerCut (flipOuter g)
  let G := retained (event g) r
  let H := retained (event h) r
  have mg : MeasurableSet G :=
    (event_meas a.flat.meas).inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have mh : MeasurableSet H :=
    (event_meas c.meas).inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  obtain ⟨hm,he⟩ := preserved_low a b c
  have em := measureReal_congr hm
  have ej := measureReal_congr he
  have sg : G ⊆ event g := inter_subset_left
  have sh : H ⊆ event h := inter_subset_left
  have jg : both G ⊆ both (event g) := fun _ h => ⟨sg h.1,sg h.2⟩
  have jh : both H ⊆ both (event h) := fun _ h => ⟨sh h.1,sh h.2⟩
  rw [measureReal_sdiff sg mg,measureReal_sdiff sh mh] at em
  rw [measureReal_sdiff jg (both_meas mg),measureReal_sdiff jh (both_meas mh)] at ej
  have eq := le_antisymm (a.flat.opt.1 h c.meas.nullMeasurable) (c.opt g a.flat.meas)
  simp only [point,tilt,zero_mul,add_zero,agreement_event a.flat.meas,agreement_event c.meas] at eq
  change 1-2*M (event g)+2*J (event g) = 1-2*M (event h)+2*J (event h) at eq
  change M G-J G=M H-J H
  unfold Tree.M Tree.J at eq ⊢
  linarith only [em,ej,eq]

theorem lower : (3+Sharp.κ₀)/8 =
    t g*(1-(t g)^2) - (t g)^2*(1-t g)^2 + t g*(1-t g)^3 +
    (t g)^2*((q g-t g)*ZPlateau.u g-area f)+score g h 1 := by
  have hr := retained_score a b
  have hs := same_retained a b c
  have he := flip_score c.meas g
  dsimp only at hr hs he
  rw [hs,he] at hr
  have hm := agreement_event a.flat.meas
  rw [a.term.sel.score] at hm
  change completedIidOptimum (volume : Measure I) = 1-2*M (event g)+2*J (event g) at hm
  unfold Sharp.κ₀
  linarith only [hr,hm]

#print axioms lower

end Colouring.Continuum.Large
