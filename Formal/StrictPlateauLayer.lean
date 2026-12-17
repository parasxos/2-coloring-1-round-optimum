module

public import StrictPlateauMissing

@[expose] public section


/-! Z07. Integrating the exceptional length in the right tail gives
exactly the one-sided overflow from the bottom insertion problem. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.ZPlateau

variable {f : Rule}
def exc (f : Rule) (x : I) := volume.real {y | y < lowerCut f ∧ x < upperTrace f y}

lemma exc_int (f : Rule) : Integrable (exc f) volume := by
  have ha : Antitone (exc f) := fun _ _ h => measureReal_mono (fun _ hx => ⟨hx.1,h.trans_lt hx.2⟩)
  exact int_unit ha.measurable (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

lemma lower_exc (f : Rule) (x : I) : q f ≤ A f x + exc f x := by
  have e : Iio (lowerCut f) ⊆ {y | upperTrace f y ≤ x} ∪ {y | y < lowerCut f ∧ x < upperTrace f y} := by
    intro y hy
    exact (le_or_gt (upperTrace f y) x).imp_right (fun k => ⟨hy,k⟩)
  have he := (measureReal_mono (μ:=volume) e).trans (measureReal_union_le _ _)
  rw [measureReal_def volume (Iio _),unitInterval.volume_Iio,ENNReal.toReal_ofReal (lowerCut f).2.1] at he
  exact he

theorem exc_eq (ha : Alternating f) : (∫ x in Ioo (edge f) 1, exc f x) = overflow f := by
  let S := {p : I × I | p.1 < upperTrace f p.2}
  have ms : MeasurableSet S := measurableSet_lt measurable_fst
    ((upperTrace_mono ha).measurable.comp measurable_snd)
  let g := S.indicator (1:I × I → ℝ)
  let R := Ioo (edge f) (1:I)
  let L := Iio (lowerCut f)
  have ig : Integrable g ((volume.restrict R).prod (volume.restrict L)) :=
    (integrable_const 1).indicator ms
  have e (x : I) : exc f x = ∫ y in L, g (x,y) := by
    let V := {y | x < upperTrace f y}
    have mv : MeasurableSet V := measurableSet_lt measurable_const (upperTrace_mono ha).measurable
    change volume.real (L ∩ V) = ∫ y in L, V.indicator (1:I → ℝ) y
    rw [integral_indicator_one mv,measureReal_def,measureReal_def,Measure.restrict_apply mv,inter_comm]
  simp_rw [e]
  rw [integral_integral_swap (f:=fun x y => g (x,y)) ig]
  apply setIntegral_congr_fun measurableSet_Iio
  intro y _
  change (∫ x in R, (Iio (upperTrace f y)).indicator (1:I → ℝ) x) =
    max ((upperTrace f y:ℝ)-(edge f:ℝ)) 0
  have eq : Iio (upperTrace f y) ∩ R = Ioo (edge f) (upperTrace f y) := by
    ext x
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans_le (upperTrace f y).2.2⟩⟩
  rw [integral_indicator_one measurableSet_Iio,measureReal_def,Measure.restrict_apply measurableSet_Iio,
    eq,unitInterval.volume_Ioo,← unitInterval.volume_Icc,← measureReal_def,unit_len]

#print axioms exc_eq
end Colouring.Continuum.ZPlateau
