module

public import TreePairLocal
public import TreeVariation

@[expose] public section


/-!
M06. Integrated fields on ordered pairs. The shared-pair interaction is
a product of two independent one-variable section integrals.
-/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.PairStep

abbrev inward : (P × I) ≃ᵐ T := MeasurableEquiv.prodComm
abbrev outward : (P × I) ≃ᵐ T := MeasurableEquiv.prodAssoc

lemma inward_mp : MeasurePreserving inward volume volume := Measure.measurePreserving_swap
lemma outward_mp : MeasurePreserving outward volume volume := volume_preserving_prodAssoc

def row (e : (P × I) ≃ᵐ T) (F : T → ℝ) (p : P) := ∫ z, F (e (p,z))

lemma row_meas (e : (P × I) ≃ᵐ T) {F : T → ℝ} (h : Measurable F) :
    Measurable (row e F) :=
  (h.comp e.measurable).stronglyMeasurable.integral_prod_right'.measurable

lemma row_int {e : (P × I) ≃ᵐ T} (he : MeasurePreserving e volume volume)
    {F : T → ℝ} (h : Integrable F volume) : Integrable (row e F) volume :=
  (show Integrable (F ∘ e) ((volume : Measure P).prod volume) from
    he.integrable_comp_of_integrable h).integral_prod_left

lemma row_bound (e : (P × I) ≃ᵐ T) (f g : Rule) (p : P) :
    ‖row e (diff f g) p‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const 1) (Eventually.of_forall (fun _ => norm_diff _ _ _))).trans
  simp

def gate (e : (P × I) ≃ᵐ T) (S : Set P) (F : T → ℝ) :=
  {x | (e.symm x).1 ∈ S}.indicator F

lemma gate_int (e : (P × I) ≃ᵐ T) {S : Set P} (hs : MeasurableSet S)
    {F : T → ℝ} (h : Integrable F volume) : Integrable (gate e S F) volume :=
  h.indicator (hs.preimage e.symm.measurable.fst)

lemma gate_eq {e : (P × I) ≃ᵐ T} (he : MeasurePreserving e volume volume)
    {S : Set P} (hs : MeasurableSet S) {F : T → ℝ} (h : Integrable F volume) :
    (∫ x, gate e S F x) = ∫ p in S, row e F p := by
  have hh := he.integrable_comp_of_integrable (gate_int e hs h)
  erw [← he.integral_comp' (gate e S F),Measure.volume_eq_prod,integral_prod _ hh,
    ← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ S <;> simp [gate,row,indicator,hp]

def gain (t : ℝ) (f u v : Rule) (p : P) :=
  row inward (linear t f u) p + row outward (linear t f v) p -
  row inward (diff f u) p * row outward (diff f v) p

variable {f u v : Rule}

lemma linear_meas (t : ℝ) (hf : Measurable f) (hu : Measurable u) : Measurable (linear t f u) :=
  (measurable_const.sub (meas_incident hf)).mul (meas_diff hf hu)

lemma gain_meas (t : ℝ) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Measurable (gain t f u v) :=
  ((row_meas inward (linear_meas t hf hu)).add (row_meas outward (linear_meas t hf hv))).sub
    ((row_meas inward (meas_diff hf hu)).mul (row_meas outward (meas_diff hf hv)))

lemma shared_int (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Integrable (fun p => row inward (diff f u) p * row outward (diff f v) p) volume := by
  refine Integrable.of_bound ((row_meas inward (meas_diff hf hu)).mul
    (row_meas outward (meas_diff hf hv))).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (row_bound _ _ _ _)).trans (row_bound _ _ _ _)

lemma gain_int (t : ℝ) (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Integrable (gain t f u v) volume :=
  ((row_int inward_mp (variation t hf hu).1).add
    (row_int outward_mp (variation t hf hv).1)).sub (shared_int hf hu hv)

def shared (f u v : Rule) (p : P × P) :=
  diff f u (p.2.1,p.1) * diff f v (p.1.1,p.1.2,p.2.2)

lemma shared_meas (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Measurable (shared f u v) :=
  ((meas_diff hf hu).comp (show Measurable fun p : P × P => (p.2.1,p.1) by fun_prop)).mul
    ((meas_diff hf hv).comp
      (show Measurable fun p : P × P => (p.1.1,p.1.2,p.2.2) by fun_prop))

lemma shared_full_int (hf : Measurable f) (hu : Measurable u) (hv : Measurable v) :
    Integrable (shared f u v) volume := by
  refine Integrable.of_bound (shared_meas hf hu hv).aestronglyMeasurable 1 ?_
  filter_upwards with p
  rw [shared,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_diff _ _ _)).trans (norm_diff _ _ _)

lemma shared_eq (hf : Measurable f) (hu : Measurable u) (hv : Measurable v)
    {S : Set P} (hs : MeasurableSet S) :
    (∫ p, (S ×ˢ (univ : Set P)).indicator (shared f u v) p) =
      ∫ p in S, row inward (diff f u) p * row outward (diff f v) p := by
  rw [integral_indicator (hs.prod MeasurableSet.univ),Measure.volume_eq_prod,
    setIntegral_prod _ (shared_full_int hf hu hv).integrableOn]
  apply integral_congr_ae
  filter_upwards with p
  rw [setIntegral_univ]
  exact integral_prod_mul (μ := volume) (ν := volume)
    (fun z => diff f u (z,p)) (fun w => diff f v (p.1,p.2,w))

end Colouring.Continuum.PairStep
