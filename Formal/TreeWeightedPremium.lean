module

public import TreeWeightedDerivative
public import TreeWeightedPins

@[expose] public section


/-! W06. Differentiate the two transported interfaces, retaining
both possible placements of the incoming pair. -/

open MeasureTheory Set Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Colouring.Tree
open Collapse (Bounded)

variable {f : Rule} {g : I → ℝ} {a z c τ : ℝ}


def charges (f : Rule) (a z c : ℝ) (w : I → ℝ) :=
  a^2*z*c*(∫ p : I × I, w p.1*w p.2*Action.one (selected f) p) +
    a*z^2*c*(∫ i, w i*(Iio (lowerCut f)).indicator (1:I→ℝ) i)

lemma bounded_row {A : Set (I × I)} (hA : MeasurableSet A) : Bounded (Action.row A) :=
  Bounded.unit (Action.row_meas hA) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

lemma bounded_col {A : Set (I × I)} (hA : MeasurableSet A) : Bounded (Action.col A) :=
  Bounded.unit (Action.col_meas hA) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)

lemma bcharges (hf : Measurable f) (a z c : ℝ) : Bounded (premium f a z c) :=
  ((Bounded.const _).mul ((bounded_row (selected_meas hf)).add
    (bounded_col (selected_meas hf)))).add
    ((Bounded.const _).mul (Bounded.one.indicator measurableSet_Iio))

theorem pair_slots (hg : Bounded g) {A : Set (I × I)} (hA : MeasurableSet A) :
    (∫ p : I × I, (g p.1+g p.2)*Action.one A p) =
      ∫ i, g i*(Action.row A i+Action.col A i) := by
  have ha := Bounded.one.indicator hA
  have hi := ((hg.comp (measurable_fst (β:=I))).mul ha).int
  have hj := ((hg.comp (measurable_snd (α:=I))).mul ha).int
  simp_rw [add_mul,mul_add]
  rw [integral_add hi hj,integral_add (hg.mul (bounded_row hA)).int (hg.mul (bounded_col hA)).int]
  congr 1
  · rw [Measure.volume_eq_prod,integral_prod _ hi]
    apply integral_congr_ae
    filter_upwards with x
    change (∫ y, g x*({y | (x,y)∈A}).indicator (1:I→ℝ) y) = _
    rw [integral_const_mul,integral_indicator_one (show MeasurableSet {y | (x,y)∈A} from
      hA.preimage (measurable_const.prodMk measurable_id))]
    rfl
  · rw [Measure.volume_eq_prod,integral_prod_symm _ hj]
    apply integral_congr_ae
    filter_upwards with y
    change (∫ x, g y*({x | (x,y)∈A}).indicator (1:I→ℝ) x) = _
    rw [integral_const_mul,integral_indicator_one (show MeasurableSet {x | (x,y)∈A} from
      hA.preimage (measurable_id.prodMk measurable_const))]
    rfl

theorem charges_deriv (hf : Measurable f) (hg : Bounded g) (a z c : ℝ) :
    HasDerivAt (fun t => charges f a z c (weight g t))
      (a*(∫ i, g i*premium f a z c i)) 0 := by
  have hs := selected_meas hf
  have h₁ := ((ProductLaw.prepend (hg.comp measurable_fst)
    (ProductLaw.one (hg.comp measurable_snd))).diff (Bounded.one.indicator hs)).const_mul (a^2*z*c)
  have h₂ := ((ProductLaw.one hg).diff
    (Bounded.one.indicator (show MeasurableSet (Iio (lowerCut f)) from measurableSet_Iio))).const_mul
      (a*z^2*c)
  have hd : a*(∫ i, g i*premium f a z c i) =
      a^2*z*c*(∫ p : I × I, (g p.1+g p.2)*Action.one (selected f) p) +
      a*z^2*c*(∫ i, g i*(Iio (lowerCut f)).indicator (1:I→ℝ) i) := by
    rw [pair_slots hg hs,← integral_const_mul,← integral_const_mul,← integral_const_mul,
      ← integral_add ((hg.mul ((bounded_row hs).add (bounded_col hs))).int.const_mul _)
        ((hg.mul (Bounded.one.indicator measurableSet_Iio)).int.const_mul _)]
    apply integral_congr_ae
    filter_upwards with i
    unfold premium
    ring
  rw [hd]
  exact h₁.add h₂

#print axioms charges_deriv
end Colouring.Continuum.WeightedLayer
