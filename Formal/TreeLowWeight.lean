module

public import TreeCollapseLoss

@[expose] public section


/-! F04. The collapsed low law with additional mass on the initial
class. The open interval between the initial class and the smaller
cut carries no weight. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Collapse
open Colouring.Tree

def old (f : Rule) := (Ici (t f)).indicator (1 : I → ℝ)
def lowWeight (f : Rule) (s : I) (α : ℝ) (i : I) :=
  old f i + (((t f:ℝ)+α)/s)*start s i

def exL (f : Rule) (s : I) : Set (I × I) :=
  {p | s > p.1 ∧ q f < p.2 ∨ t f ≤ p.1 ∧ p.1 < q f ∧ q f < p.2 ∧ upperTrace f p.1 < p.2}

def exR (f : Rule) (s : I) : Set (I × I) := Ioi (t f) ×ˢ Iio s

variable {f : Rule} {s : I} {τ α : ℝ}

lemma bOld (f : Rule) : Bounded (old f) := Bounded.one.indicator measurableSet_Ici

lemma old_mem {x : I} (hx : t f ≤ x) : old f x = 1 :=
  indicator_of_mem (show x ∈ Ici (t f) from hx) _

lemma old_out {x : I} (hx : x < t f) : old f x = 0 :=
  indicator_of_notMem (show x ∉ Ici (t f) from hx.not_ge) _

lemma old_mass (f : Rule) : (∫ x, old f x) = 1-(t f:ℝ) := by
  rw [old,integral_indicator_one measurableSet_Ici,measureReal_def,unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (t f).2.2)]

lemma lowWeight_zero (f : Rule) (s : I) : lowWeight f s 0 = W (shift s (t f)) := by
  funext x
  unfold lowWeight W shift
  rcases lt_or_ge x (t f) with hx|hx
  · rw [old_out hx,start_mem hx]
    ring
  rw [old_mem hx,start_out hx]
  ring

lemma bLowWeight (f : Rule) (s : I) (α : ℝ) : Bounded (lowWeight f s α) :=
  (bOld f).add ((Bounded.const _).mul (bstart s))

lemma lowWeight_nn (f : Rule) (s : I) (hα : 0 ≤ α) : ∀ x, 0 ≤ lowWeight f s α x := by
  intro x
  exact add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
    (mul_nonneg (div_nonneg (add_nonneg (t f).2.1 hα) s.2.1)
      (indicator_nonneg (fun _ _ => zero_le_one) _))

lemma lowWeight_mass (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ x, lowWeight f s α x) = 1+α := by
  unfold lowWeight
  rw [integral_add (bOld f).int ((bstart s).int.const_mul _),integral_const_mul,
    old_mass,start_val,div_mul_cancel₀ _ (show (0:ℝ) < s from s_pos a hs).ne']
  ring

lemma lowWeight_high (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) {x : I}
    (hx : t f ≤ x) : lowWeight f s α x = 1 := by
  rw [lowWeight,old_mem hx,start_out ((t_above a hs).le.trans hx),mul_zero,add_zero]

lemma lowWeight_tail (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ)
    {z : I} (hz : t f ≤ z) :
    (∫ x in Ioi z, lowWeight f s α x) = 1-(z:ℝ) := by
  have he : (∫ x in Ioi z, lowWeight f s α x) = ∫ _ in Ioi z, (1:ℝ) := by
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    exact fun x hx => lowWeight_high a hs α (hz.trans (le_of_lt hx))
  rw [he,setIntegral_const,smul_eq_mul,mul_one,measureReal_def,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr z.2.2)]

lemma lowWeight_initial (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) {x : I}
    (hx : x < s) : lowWeight f s α x = ((t f:ℝ)+α)/s := by
  rw [lowWeight,old_out (lt_trans hx (t_above a hs)),start_mem hx,mul_one,zero_add]

lemma lowWeight_start (a : Onset τ f) (hs : (s:ℝ) = 1-τ) (α : ℝ) :
    (∫ x in Iio s, lowWeight f s α x) = (t f:ℝ)+α := by
  have he : (∫ x in Iio s, lowWeight f s α x) = ∫ _ in Iio s, ((t f:ℝ)+α)/s :=
    setIntegral_congr_fun measurableSet_Iio fun _ hx => lowWeight_initial a hs α hx
  rw [he,setIntegral_const,massIio,smul_eq_mul,
    mul_div_cancel₀ _ (show (0:ℝ) < s from s_pos a hs).ne']

lemma exL_meas (ha : Alternating f) (s : I) : MeasurableSet (exL f s) :=
  ((measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const measurable_snd)).union
  ((measurableSet_le measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (f:=fun p : I × I => upperTrace f p.1) (g:=Prod.snd) ((upperTrace_mono ha).measurable.comp measurable_fst) measurable_snd))))

lemma exR_meas (f : Rule) (s : I) : MeasurableSet (exR f s) :=
  measurableSet_Ioi.prod measurableSet_Iio

lemma exL_high {p : I × I} (h : p ∈ exL f s) : q f < p.2 :=
  h.elim And.right (fun e => e.2.2.1)

lemma ex_disjoint (a : Onset τ f) (hs : (s:ℝ) = 1-τ) : Disjoint (exL f s) (exR f s) :=
  disjoint_left.mpr fun _ hl hr =>
    (exL_high hl).not_ge ((le_of_lt hr.2).trans ((t_above a hs).le.trans a.orient))

end Colouring.Continuum.Collapse
