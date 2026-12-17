module

public import StrictLargeLower

@[expose] public section


/-! A12. Complementation inside a retained cube with absolute mass. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree Removal
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))


def hcube (s : Set I) := s ×ˢ s ×ˢ s

lemma interval_flip {S : Set I} (hs : MeasurableSet S) {F : Event}
    (hf : MeasurableSet F) (h : F ⊆ hcube S) :
    M (hcube S \ F) = volume.real S^3-M F ∧
    J (hcube S \ F) = volume.real S^4-2*volume.real S*M F+J F := by
  have hc : volume.real (hcube S) = volume.real S^3 := by
    rw [hcube,vprod,vprod]; ring
  have hb : volume.real (S ×ˢ hcube S) = volume.real S^4 := by
    rw [vprod,hc]; ring
  refine ⟨by rw [Tree.M,measureReal_sdiff h hf,hc];rfl,?_⟩
  let A := S ×ˢ F
  let B := rot ⁻¹' A
  have ha : MeasurableSet A := hs.prod hf
  have hu : A ∪ B ⊆ S ×ˢ hcube S := by
    rintro ⟨x,y,z,w⟩ (⟨hx,hf'⟩|⟨hw,hf'⟩)
    · exact ⟨hx,h hf'⟩
    · exact ⟨(h hf').1,(h hf').2.1,(h hf').2.2,hw⟩
  have hi : B ∩ A = both F := by
    ext ⟨x,y,z,w⟩
    exact ⟨fun hp => ⟨hp.1.2,hp.2.2⟩,fun hp =>
      ⟨⟨(h hp.2).2.2,hp.1⟩,⟨(h hp.1).1,hp.2⟩⟩⟩
  have hd : both (hcube S \ F) = (S ×ˢ hcube S) \ (A ∪ B) := by
    ext ⟨x,y,z,w⟩
    simp only [both,hcube,A,B,mem_inter_iff,mem_preimage,rot,Tree.left,
      Set.mem_sdiff,mem_union,mem_prod]
    tauto
  have hi' := measureReal_union_add_inter (μ := volume) (s := B) ha
  have he : volume.real B = volume.real A :=
    rot_pres.measureReal_preimage ha.nullMeasurableSet
  have ht : volume.real A = volume.real S*M F := vprod _ _
  rw [hi,union_comm,he,ht] at hi'
  rw [Tree.J,hd,measureReal_sdiff hu (ha.union (ha.preimage rot_pres.measurable)),hb,Tree.J]
  linarith

lemma stats_congr {F G : Event} (he : F =ᵐ[volume] G) : M F = M G ∧ J F = J G := by
  refine ⟨measureReal_congr he,measureReal_congr ?_⟩
  have ml : MeasurePreserving Tree.left volume volume := measurePreserving_snd.comp rot_pres
  filter_upwards [ml.quasiMeasurePreserving.ae he,measurePreserving_snd.quasiMeasurePreserving.ae he]
    with p hl hr
  exact and_congr hl hr

theorem flip_score (hh : Measurable h) (g : Rule) :
    let r := retained (event h) (lowerCut (flipOuter g))
    M r-J r = t g*(1-t g)^3 + score g h 1 := by
  let v := lowerCut (flipOuter g)
  let S := Ioc v 1
  let r := retained (event h) v
  have hr : MeasurableSet r :=
    (event_meas hh).inter (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))
  have he : piece g h 1 =ᵐ[volume] (hcube S \ r) := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (volume.ae_ne (1:I)),
      measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_fst.quasiMeasurePreserving.ae
        (volume.ae_ne (1:I))),
      measurePreserving_snd.quasiMeasurePreserving.ae (measurePreserving_snd.quasiMeasurePreserving.ae
        (volume.ae_ne (1:I)))] with p hx hy hz
    have hu : p.1 < 1 := lt_of_le_of_ne p.1.2.2 hx
    have hw : p.2.1 < 1 := lt_of_le_of_ne p.2.1.2.2 hy
    have hi : p.2.2 < 1 := lt_of_le_of_ne p.2.2.2.2 hz
    simp only [piece,hcube,S,r,retained,Set.mem_sdiff,mem_prod,mem_inter_iff,mem_compl_iff,
      mem_Ioc,mem_Ioo,v,hu,hw,hi,hu.le,hw.le,hi.le,and_true]
    tauto
  have hv : volume.real S = 1-t g := len (show v≤1 from v.2.2)
  obtain ⟨hm,hj⟩ := interval_flip (show MeasurableSet S from measurableSet_Ioc) hr inter_subset_right
  obtain ⟨hm',hj'⟩ := stats_congr he
  rw [hv] at hm hj
  change M r - J r = _
  rw [score,hm',hj',hm,hj]
  ring

#print axioms flip_score

end Colouring.Continuum.Large
