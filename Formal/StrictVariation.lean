module

public import StrictTransport

@[expose] public section


/-!
M03. Finite, exact response formula, before any localization.
The two neighbouring updates retain their product in the cost.
-/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

abbrev T := I × I × I

def bit (b : Bool) : ℝ := if b then 1 else 0
def diff (f g : Rule) (x : T) : ℝ := bit (g x) - bit (f x)
def prior (f : Rule) (x : T) (z : I) := f (z,x.1,x.2.1)
def after (f : Rule) (x : T) (z : I) := f (x.2.1,x.2.2,z)
def incident (f : Rule) (x : T) : ℝ := (mass (prior f x) : ℝ) + mass (after f x)
def linear (t : ℝ) (f g : Rule) (x : T) : ℝ := (1-t/2-incident f x)*diff f g x
def interaction (f g : Rule) (x : Q) : ℝ :=
  diff f g (x 0,x 1,x 2)*diff f g (x 1,x 2,x 3)

variable {f g : Rule}
theorem meas_prior (hf : Measurable f) :
    Measurable (fun p : T × I => prior f p.1 p.2) :=
  hf.comp (show Measurable (fun p : T × I => (p.2,p.1.1,p.1.2.1)) by fun_prop)
theorem meas_after (hf : Measurable f) :
    Measurable (fun p : T × I => after f p.1 p.2) :=
  hf.comp (show Measurable (fun p : T × I => (p.1.2.1,p.1.2.2,p.2)) by fun_prop)
theorem meas_incident (hf : Measurable f) : Measurable (incident f) :=
  (mass_meas (f:=prior f) (meas_prior hf)).subtype_val.add
    (mass_meas (f:=after f) (meas_after hf)).subtype_val
theorem meas_diff (hf : Measurable f) (hg : Measurable g) : Measurable (diff f g) :=
  ((measurable_of_finite bit).comp hg).sub ((measurable_of_finite bit).comp hf)

theorem norm_diff (f g : Rule) (x : T) : ‖diff f g x‖ ≤ 1 := by
  unfold diff bit
  split_ifs <;> norm_num

theorem delta_integrable (hf : Measurable f) (hg : Measurable g) :
    Integrable (diff f g) volume :=
  Integrable.of_bound (meas_diff hf hg).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (norm_diff f g))

private theorem bit_integral {X : Type*} [MeasureSpace X] [IsProbabilityMeasure (volume : Measure X)]
    {u : X → Bool} (hu : Measurable u) :
    Integrable (fun x => bit (u x)) volume ∧
    (∫ x, bit (u x)) = volume.real {x | u x = true} := by
  refine ⟨Integrable.of_bound ((measurable_of_finite bit).comp hu).aestronglyMeasurable 1
    (Filter.Eventually.of_forall (by intro x; simp only [bit]; split <;> norm_num)),?_⟩
  simpa [bit,Set.indicator] using (integral_indicator_one (μ:=volume)
    (show MeasurableSet {x | u x = true} from measurableSet_eq_fun hu measurable_const))

theorem mean_change (hf : Measurable f) (hg : Measurable g) :
    (∫ x, diff f g x) = mean g - mean f := by
  unfold diff mean
  rw [integral_sub (bit_integral hg).1 (bit_integral hf).1,
    (bit_integral hg).2,(bit_integral hf).2]

private def charge (u : T → I → Bool) (f g : Rule) (p : T × I) : ℝ :=
  (1-2*bit (u p.1 p.2))*diff f g p.1

private def fieldCost (u : T → I → Bool) (f g : Rule) (x : T) : ℝ :=
  (1-2*(mass (u x):ℝ))*diff f g x

private theorem field_integral (hf : Measurable f) (hg : Measurable g)
    {u : T → I → Bool} (hu : Measurable (fun p : T × I => u p.1 p.2))
    {w : Q → T × I} (hw : MeasurePreserving w volume volume) :
    Integrable (fun x => charge u f g (w x)) volume ∧
    Integrable (fieldCost u f g) volume ∧
    (∫ x, charge u f g (w x)) = ∫ y, fieldCost u f g y := by
  have hc : Measurable (charge u f g) :=
    (measurable_const.sub (measurable_const.mul ((measurable_of_finite bit).comp hu))).mul
      ((meas_diff hf hg).comp measurable_fst)
  have ih : Integrable (charge u f g) volume := by
    refine Integrable.of_bound hc.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
    intro p
    rw [charge,norm_mul]
    unfold bit
    split <;> norm_num <;> exact norm_diff ..
  have eq : (fun x => ∫ y, charge u f g (x,y)) = fieldCost u f g := by
    funext x
    have hu' : Measurable (u x) := hu.comp (measurable_const.prodMk measurable_id)
    have h := bit_integral hu'
    simp only [charge,fieldCost,integral_mul_const,integral_sub (integrable_const 1)
      (h.1.const_mul 2),integral_const_mul,h.2,integral_const,probReal_univ,one_smul]
    rfl
  refine ⟨hw.integrable_comp_of_integrable ih,?_,?_⟩
  · rw [← eq]; exact ih.integral_prod_left
  · rw [← integral_map hw.aemeasurable (hc.aestronglyMeasurable), hw.map_eq,
      ← eq]
    exact integral_prod _ ih

private def leftQ (x : Q) : T × I := ((x 0,x 1,x 2),x 3)
private def rightQ (x : Q) : T × I := ((x 1,x 2,x 3),x 0)

private theorem leave (i : Fin 4) :
    MeasurePreserving (fun x : Q =>
      ((x (i.succAbove 0),x (i.succAbove 1),x (i.succAbove 2)),x i)) volume volume :=
  (triple_pres.prod (MeasurePreserving.id volume)).comp
    (Measure.measurePreserving_swap.comp (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => I) i))

theorem integrable_interaction (hf : Measurable f) (hg : Measurable g) :
    Integrable (interaction f g) volume := by
  have hl := (meas_diff hf hg).comp (show Measurable (fun x : Q => (x 0,x 1,x 2)) by fun_prop)
  have hr := (meas_diff hf hg).comp (show Measurable (fun x : Q => (x 1,x 2,x 3)) by fun_prop)
  refine Integrable.of_bound (hl.mul hr).aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
  intro x
  rw [interaction,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_diff ..)).trans (norm_diff ..)

private theorem edge_integrable (hf : Measurable f) : Integrable (edgeValue f) volume := by
  have h : Measurable (edgeValue f) := Measurable.ite
    (measurableSet_eq_fun (hf.comp (by fun_prop)) (hf.comp (by fun_prop)))
    measurable_const measurable_const
  refine Integrable.of_bound h.aestronglyMeasurable 1 (Filter.Eventually.of_forall ?_)
  intro x
  unfold edgeValue
  split <;> norm_num

private theorem edge_formula (f g : Rule) (x : Q) :
    edgeValue f x - edgeValue g x =
      charge (after f) f g (leftQ x) + charge (prior f) f g (rightQ x) - 2*interaction f g x := by
  simp only [edgeValue,charge,after,prior,leftQ,rightQ,interaction,diff]
  cases f (x 0,x 1,x 2) <;> cases f (x 1,x 2,x 3) <;>
    cases g (x 0,x 1,x 2) <;> cases g (x 1,x 2,x 3) <;> norm_num [bit]

theorem variation (t : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Integrable (linear t f g) volume ∧
    tilt t (point f) - tilt t (point g) =
      2 * ((∫ x, linear t f g x) - ∫ x, interaction f g x) := by
  obtain ⟨il,il',el⟩ := field_integral hf hg (u:=after f) (meas_after hf)
    (w:=leftQ) (leave 3)
  obtain ⟨ir,ir',er⟩ := field_integral hf hg (u:=prior f) (meas_prior hf)
    (w:=rightQ) (leave 0)
  have he : agreement volume f - agreement volume g =
      (∫ x, fieldCost (after f) f g x) + (∫ x, fieldCost (prior f) f g x) -
      2 * ∫ x, interaction f g x := by
    unfold agreement
    erw [← integral_sub (edge_integrable hf) (edge_integrable hg),← el,← er,
      ← integral_add il ir, ← integral_const_mul,← integral_sub (il.add ir)
        ((integrable_interaction hf hg).const_mul 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall (edge_formula f g))
  have hl : linear t f g = fun x =>
      (fieldCost (after f) f g x + fieldCost (prior f) f g x - t * diff f g x) * (1/2) := by
    funext x
    unfold linear fieldCost incident
    ring
  have it := (delta_integrable hf hg).const_mul t
  rw [hl]
  refine ⟨((il'.add ir').sub it).mul_const _,?_⟩
  erw [integral_mul_const, integral_sub (il'.add ir') it, integral_add il' ir',
      integral_const_mul,mean_change hf hg]
  simp only [tilt,point]
  linarith only [he]
end Colouring.Continuum
