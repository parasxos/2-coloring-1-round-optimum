module

public import SharpHighEvent
public import TreeCollapseLow
public import RawDensity

@[expose] public section


/-! Move the ordinary ranks to the weighted old law. All full-degree
assumptions are transported by absolute continuity. -/

open MeasureTheory Set
open scoped unitInterval ENNReal
noncomputable section
namespace Colouring.Continuum.High
open Colouring.Tree

variable {f : Rule} {w : I → ℝ} {S : Set I} {A : Set (I × I)}

def oldLaw (w : I → ℝ) := volume.withDensity fun x => ENNReal.ofReal (w x)

lemma old_finite (hw : Collapse.Bounded w) : IsFiniteMeasure (oldLaw w) := by
  obtain ⟨B,hB⟩ := hw.bound
  exact isFiniteMeasure_withDensity (ne_of_lt <|
    lt_of_le_of_lt (lintegral_mono (g := fun _ => ENNReal.ofReal B)
      (fun x => ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hB x)))) (by simp))

lemma old_ac (hw : Measurable w) : law₃ (oldLaw w) ≪ volume := by
  unfold law₃ oldLaw
  rw [prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal,
    prod_withDensity hw.ennreal_ofReal (by fun_prop)]
  exact withDensity_absolutelyContinuous _ _

lemma old_single (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hS : MeasurableSet S) :
    (oldLaw w).real S = ∫ x in S, w x := by
  rw [← integral_indicator_one hS,← integral_indicator hS,oldLaw,
    integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (by filter_upwards with x; finiteness)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ S <;> simp [hx,ENNReal.toReal_ofReal (hn x),indicator]

lemma old_pair (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) (hA : MeasurableSet A) :
    ((oldLaw w).prod (oldLaw w)).real A = ∫ p in A, w p.1*w p.2 := by
  rw [← integral_indicator_one hA,← integral_indicator hA,oldLaw,
    prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (by filter_upwards with x; finiteness),Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ A <;>
    simp [hp,ENNReal.toReal_mul,ENNReal.toReal_ofReal,hn,indicator]

lemma old_mean (hf : Measurable f) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) :
    (law₃ (oldLaw w)).real (event f) = ∫ p, power₃ w p * bits f p := by
  rw [← integral_indicator_one (event_meas hf),law₃,oldLaw,
    prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal,
    prod_withDensity hw.ennreal_ofReal (by clear hf; fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by clear hf; fun_prop)
      (by filter_upwards with x; finiteness)]
  simp only [power₃,bits,ENNReal.toReal_mul,ENNReal.toReal_ofReal,hn,smul_eq_mul]
  rfl

lemma old_joint (hf : Measurable f) (hw : Measurable w) (hn : ∀ x, 0 ≤ w x) :
    (law₄ (oldLaw w)).real (both (event f)) = ∫ p, power₄ w p * Collapse.coll f p := by
  have he : (both (event f)).indicator (1 : Tree.Quad → ℝ) = Collapse.coll f := by
    funext p
    by_cases h : left p ∈ event f <;> by_cases e : p.2 ∈ event f <;>
      simp [bits,both,Collapse.coll,indicator,h,e]
  rw [← integral_indicator_one (both_meas (event_meas hf)),he,law₄,law₃,oldLaw,
    prod_withDensity hw.ennreal_ofReal hw.ennreal_ofReal,
    prod_withDensity hw.ennreal_ofReal (by clear hf; fun_prop),prod_withDensity hw.ennreal_ofReal (by clear hf; fun_prop),
    integral_withDensity_eq_integral_toReal_smul (by clear hf; fun_prop)
      (by filter_upwards with x; finiteness)]
  simp only [power₄,ENNReal.toReal_mul,ENNReal.toReal_ofReal,hn,smul_eq_mul]
  rfl

#print axioms old_joint
end Colouring.Continuum.High
