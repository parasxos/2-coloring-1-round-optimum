module

public import ContactData
public import TreeInsertion

@[expose] public section


/-! Marginal term for deletion of a measurable set. The powers in the mean
and in the joint moment differ by one. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal
open Colouring.Tree

def mask (S : Set I) (i : Fin 4) (x : Q) : ℝ := S.indicator 1 (x i)
def marginal (S : Set I) (F : Q → ℝ) (i : Fin 4) (x : Q) : ℝ := mask S i x * F x

lemma marginal_int {F : Q → ℝ} (hi : Integrable F volume) {S : Set I}
    (hs : MeasurableSet S) (i : Fin 4) : Integrable (marginal S F i) volume := by
  have he : marginal S F i = {x : Q | x i ∈ S}.indicator F := by
    funext x
    by_cases h : x i ∈ S <;> simp [marginal,mask,indicator,h]
  rw [he]
  exact hi.indicator (hs.preimage (measurable_pi_apply i))

lemma tail_pres : MeasurePreserving (fun x : Q => (x 1,x 2,x 3)) volume volume :=
  measurePreserving_snd.comp order4_pres

lemma mean_int {s : Event} (hs : MeasurableSet s) :
    Integrable (meanField s) volume :=
  tail_pres.integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator hs)

lemma joint_int {s : Event} (hs : MeasurableSet s) :
    Integrable (jointField s) volume :=
  order4_pres.integrable_comp_of_integrable ((integrable_const (1:ℝ)).indicator (both_meas hs))

lemma mean_val {s : Event} (hs : MeasurableSet s) : (∫ x, meanField s x) = M s := by
  unfold meanField
  rw [← integral_map tail_pres.aemeasurable
    (show Measurable (s.indicator (1 : Triple → ℝ)) from measurable_const.indicator hs).aestronglyMeasurable, tail_pres.map_eq, integral_indicator_one hs]
  rfl

lemma quad_val {s : Set Tree.Quad} (hs : MeasurableSet s) :
    (∫ x : Q, s.indicator (1 : Tree.Quad → ℝ) (order4 x)) = volume.real s := by
  rw [← integral_map order4_pres.aemeasurable
    (show Measurable (s.indicator (1 : Tree.Quad → ℝ)) from measurable_const.indicator hs).aestronglyMeasurable, order4_pres.map_eq, integral_indicator_one hs]

lemma joint_val {s : Event} (hs : MeasurableSet s) : (∫ x, jointField s x) = J s :=
  quad_val (both_meas hs)

def meanCost (S : Set I) (s : Event) (x : Q) :=
  ∑ i : Fin 3, marginal S (meanField s) i.succ x

def jointCost (S : Set I) (s : Event) (x : Q) :=
  ∑ i : Fin 4, marginal S (jointField s) i x

variable {s : Event} {S : Set I} {τ : ℝ}

lemma meanCost_int (hs : MeasurableSet s) (hS : MeasurableSet S) :
    Integrable (meanCost S s) volume :=
  integrable_finsetSum _ (fun i _ => marginal_int (mean_int hs) hS i.succ)

lemma jointCost_int (hs : MeasurableSet s) (hS : MeasurableSet S) :
    Integrable (jointCost S s) volume :=
  integrable_finsetSum _ (fun i _ => marginal_int (joint_int hs) hS i)

theorem first_order (hs : MeasurableSet s) (hS : MeasurableSet S) (hb : Best τ s) :
    τ * (∫ x, meanCost S s x) - (∫ x, jointCost S s x) =
      (3*τ*M s - 4*J s) * volume.real S := by
  have he := hb.clone_constant hs
  have hi := mean_int hs
  have hj := joint_int hs
  have eq : (∫ x in S, clone τ s x) = (3*τ*M s - 4*J s) * volume.real S := by
    rw [integral_congr_ae (ae_restrict_of_ae he), setIntegral_const, smul_eq_mul, mul_comm]
  unfold clone at eq
  have h₁ : ∀ i : Fin 3, i ∈ Finset.univ → IntegrableOn (slot (meanField s) i.succ) S volume :=
    fun i _ => (slot_int hi i.succ).integrableOn
  have h₂ : ∀ i : Fin 4, i ∈ Finset.univ → IntegrableOn (slot (jointField s) i) S volume :=
    fun i _ => (slot_int hj i).integrableOn
  rw [integral_sub ((integrable_finsetSum _ h₁).const_mul _) (integrable_finsetSum _ h₂),
    integral_const_mul,integral_finsetSum _ h₁,integral_finsetSum _ h₂] at eq
  simp_rw [slot_integral hi hS,slot_integral hj hS] at eq
  unfold meanCost jointCost
  rw [integral_finsetSum _ (fun i _ => marginal_int hi hS i.succ),
    integral_finsetSum _ (fun i _ => marginal_int hj hS i)]
  exact eq

end Colouring.Continuum.Removal
#print axioms Colouring.Continuum.Removal.first_order
