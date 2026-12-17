module

public import LargeVolume

@[expose] public section


/-! A12. Slicing by the largest coordinate. The strict triangles
cover the square up to a diagonal of measure zero. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {a b d : I}

lemma under {X : Type} [MeasurableSpace X] {F : X × I → ℝ} (h : Bounded F)
    (a : I) {v : X → I} (hv : Measurable v) :
    Bounded (fun x => ∫ y in Ioo a (v x), F (x,y)) := by
  let R := {p : X × I | a < p.2 ∧ p.2 < v p.1}
  have hm : MeasurableSet R := (measurableSet_lt (α:=I) measurable_const measurable_snd).inter
    (measurableSet_lt (α:=I) measurable_snd (hv.comp measurable_fst))
  have eq : (fun x => ∫ y in Ioo a (v x), F (x,y)) =
      (fun x => ∫ y, R.indicator F (x,y)) := by
    funext x
    rw [← integral_indicator measurableSet_Ioo]
    rfl
  rw [eq]
  exact (h.indicator hm).row

lemma swap {F : I → I → ℝ} (h : Bounded (Function.uncurry F)) (a w : I) :
    (∫ x in Ioo a w, ∫ y in Ioo a w, F x y) =
    (∫ y in Ioo a w, ∫ x in Ioo a w, F x y) :=
  integral_integral_swap (f:=F) (h.int.mono_measure
    (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self))

lemma triangles {F : I → I → ℝ} (h : Bounded (Function.uncurry F)) (a w : I) :
    (∫ x in Ioo a w, ∫ y in Ioo a w, F x y) =
    ∫ z in Ioo a w, (∫ y in Ioo a z, F z y) + (∫ x in Ioo a z, F x z) := by
  have hr := under h a measurable_id
  have ht := under (h.comp measurable_swap) a measurable_id
  erw [integral_add hr.int.integrableOn ht.int.integrableOn]
  let R := fun x y => (Ioi x).indicator (F x) y
  have hR : Bounded (Function.uncurry R) :=
    h.indicator (measurableSet_lt measurable_fst measurable_snd)
  have he : (∫ z in Ioo a w, ∫ x in Ioo a z, F x z) =
      ∫ x in Ioo a w, ∫ y in Ioo a w, R x y := by
    rw [swap hR]
    refine setIntegral_congr_fun measurableSet_Ioo ?_
    intro z hz
    change _ = ∫ x in Ioo a w, (Iio z).indicator (fun x => F x z) x
    rw [setIntegral_indicator measurableSet_Iio,show Ioo a w ∩ Iio z = Ioo a z by
      ext x; exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans hz.2⟩,h.2⟩⟩]
  erw [he]
  erw [← integral_add hr.int.integrableOn (under hR a measurable_const).int.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro x hx
  have hh : Integrable (F x) volume := (h.comp (measurable_const.prodMk measurable_id)).int
  change _ = (∫ y in Ioo a x, F x y) + ∫ y in Ioo a w, (Ioi x).indicator (F x) y
  rw [setIntegral_indicator measurableSet_Ioi,show Ioo a w ∩ Ioi x = Ioo x w by
    ext y; exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hx.1.trans h.1,h.2⟩,h.1⟩⟩]
  exact split_interval hh hx.1.le hx.2.le

#print axioms triangles
end Colouring.Continuum.Large
