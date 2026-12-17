module

public import SharpChildTop
public import TreeTopOuter
public import TreeCollapse

@[expose] public section


/-! W10. The insertion trial clears the central top action and extends
the two exterior actions on a square. Reassign each missing central
collision to the exterior coordinate that would supply it. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer.Balance
open Colouring.Continuum.Action Collapse
variable {f : Rule} {A B : Set Pair} {r w : I}

def square (w:I) : Set Pair := Ioi w ×ˢ Ioi w
def missing (f : Rule) (w : I) := square w \ hiR f
def price (f : Rule) (r : I) (p : Pair) :=
  n f p - (1-(r:ℝ)) + row (hiC f) p.2
def charge (f : Rule) (r w : I) := ∫ p in missing f w, price f r p
def gain (f : Rule) (r w : I) :=
  outer (1-(r:ℝ)) (hiR f) (n f) - outer (1-(r:ℝ)) (hiR f ∪ square w) (n f) +
  ((1-(w:ℝ))*volume.real (hiC f) - ∫ p, one (hiC f) p * col (hiR f) p.1)

lemma square_meas (w : I) : MeasurableSet (square w) := measurableSet_Ioi.prod measurableSet_Ioi
lemma missing_meas (hf : Measurable f) (w:I) : MeasurableSet (missing f w) :=
  (square_meas w).diff (hiR_meas hf)
lemma row_bd (h : MeasurableSet A) : Bounded (row A) :=
  Bounded.unit (row_meas h) fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩
lemma col_bd (h : MeasurableSet A) : Bounded (col A) :=
  Bounded.unit (col_meas h) fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩
lemma one_bd (h : MeasurableSet A) : Bounded (one A) := Bounded.one.indicator h
lemma price_bd (hf : Measurable f) (r:I) : Bounded (price f r) :=
  ((bn hf).sub (Bounded.const _)).add ((row_bd (hiC_meas hf)).comp measurable_snd)

lemma row_eq (h : MeasurableSet A) (x:I) : (∫ y, one A (x,y)) = row A x :=
  integral_indicator_one (h.preimage (measurable_const.prodMk measurable_id))

lemma col_eq (h : MeasurableSet A) (y:I) : (∫ x, one A (x,y)) = col A y :=
  integral_indicator_one (h.preimage (measurable_id.prodMk measurable_const))

lemma row_mass (h : MeasurableSet A) : (∫ x, row A x) = volume.real A := by
  rw [← integral_indicator_one h,Measure.volume_eq_prod,integral_prod _ (one_int h)]
  exact integral_congr_ae (Eventually.of_forall fun x => (row_eq h x).symm)

lemma switch (a : MeasurableSet A) (b : MeasurableSet B) :
    (∫ p, one A p * col B p.1) = ∫ p, one B p * row A p.2 := by
  rw [Measure.volume_eq_prod,integral_prod _ ((one_bd a).mul ((col_bd b).comp measurable_fst)).int,
    integral_prod_symm (fun p => one B p * row A p.2)
      ((one_bd b).mul ((row_bd a).comp measurable_snd)).int]
  apply integral_congr_ae
  filter_upwards with x
  simp only [integral_mul_const,row_eq a,col_eq b,mul_comm (row A x)]

lemma outer_diff (hf : Measurable f) (r w:I) :
    outer (1-(r:ℝ)) (hiR f) (n f) - outer (1-(r:ℝ)) (hiR f ∪ square w) (n f) =
    ∫ p, one (missing f w) p * (n f p-(1-(r:ℝ))) := by
  have ha := one_bd (hiR_meas hf)
  have hb := one_bd ((hiR_meas hf).union (square_meas w))
  unfold outer
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_sub (ha.int.const_mul _) (ha.mul (bn hf)).int,
    ← integral_sub (hb.int.const_mul _) (hb.mul (bn hf)).int,
    ← integral_sub (((Bounded.const _).mul ha).sub (ha.mul (bn hf))).int
      (((Bounded.const _).mul hb).sub (hb.mul (bn hf))).int]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p ∈ hiR f <;> by_cases hw : p ∈ square w <;>
    simp [one,indicator,h,hw,missing] <;> ring

lemma missing_cost (hf : Measurable f) (ha : Alternating f) (hw : (w:ℝ)<plateauCut f) :
    (1-(w:ℝ))*volume.real (hiC f) - (∫ p, one (hiC f) p * col (hiR f) p.1) ≤
    ∫ p, one (missing f w) p * row (hiC f) p.2 := by
  have hc := hiC_meas hf
  have hm := missing_meas hf w
  have h₁ := (one_bd hc).mul ((col_bd (hiR_meas hf)).comp measurable_fst)
  have h₂ := (one_bd hc).mul ((col_bd hm).comp measurable_fst)
  rw [← switch hc hm,← integral_indicator_one hc,← integral_const_mul,
    ← integral_sub ((one_int hc).const_mul _) h₁.int]
  apply integral_mono_ae _ h₂.int
  · have mp : MeasurePreserving (Prod.snd : Pair → I) volume volume := measurePreserving_snd
    filter_upwards [mp.quasiMeasurePreserving.ae (volume.ae_ne (1:I))] with p hp
    by_cases h : p∈hiC f
    · have h' : w<p.1 := by
        by_contra! h'
        exact (plateau_before_cut ha ((show (p.1:ℝ) ≤ w from h').trans_lt hw)
          p.2 (lt_of_le_of_ne p.2.2.2 hp)).ne h
      have hh : Ioi w ⊆ {z | (z,p.1)∈hiR f} ∪ {z | (z,p.1)∈missing f w} :=
        fun z hz => or_iff_not_imp_left.mpr fun hn => ⟨⟨hz,h'⟩,hn⟩
      have he := (measureReal_mono (μ:=volume) hh).trans (measureReal_union_le _ _)
      rw [measureReal_def volume (Ioi w),unitInterval.volume_Ioi,
        ENNReal.toReal_ofReal (sub_nonneg.mpr w.2.2)] at he
      simp only [one,indicator_of_mem h,Pi.one_apply,mul_one,one_mul]
      exact sub_le_iff_le_add'.mpr he
    simp [one,h]
  exact ((one_int hc).const_mul _).sub h₁.int

theorem gain_le (hf : Measurable f) (ha : Alternating f) (r:I) (hw : (w:ℝ)<plateauCut f) :
    gain f r w ≤ charge f r w := by
  have hm := missing_meas hf w
  unfold gain charge
  rw [outer_diff hf]
  refine (add_le_add le_rfl (missing_cost hf ha hw)).trans_eq ?_
  rw [← integral_add ((one_bd hm).mul ((bn hf).sub (Bounded.const _))).int
    ((one_bd hm).mul ((row_bd (hiC_meas hf)).comp measurable_snd)).int,← integral_indicator hm]
  apply integral_congr_ae
  filter_upwards with p
  by_cases h : p∈missing f w <;> simp [h,one,price]

#print axioms gain_le
end Colouring.Continuum.WeightedLayer.Balance
