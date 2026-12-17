module

public import DeleteEqual

@[expose] public section


/-! E04. Three ordered trials, including the square where the outgoing
high section is fixed before the incoming section is optimized. -/
open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Intermediate
open Colouring.Tree Removal
open Collapse (Bounded n Y bn byOut)
variable {f : Rule} {τ : ℝ} {w t : I}

def allCost (f : Rule) (y : I) := ∫ z, Y f (y,z)
def highCost (f : Rule) (w y : I) := ∫ z in Ioi w, Y f (y,z)
def surplus (f : Rule) (τ : ℝ) (w x : I) :=
  ∫ z in Ioi w, max ((τ-(1-(w:ℝ)))-n f (z,x)) 0

lemma allCost_int (hf : Measurable f) : Integrable (allCost f) volume := (byOut hf).row.int

lemma highCost_int (hf : Measurable f) (w : I) : Integrable (highCost f w) volume := by
  let S := {p : I × I | w < p.2}
  have hm : MeasurableSet S := (measurableSet_Ioi (a:=w)).preimage measurable_snd
  have he (i : I) : highCost f w i = ∫ z, S.indicator (Y f) (i,z) := by
    rw [highCost,← integral_indicator measurableSet_Ioi]
    rfl
  rw [funext he]
  exact ((byOut hf).indicator hm).row.int

lemma surplus_int (hf : Measurable f) (τ : ℝ) (w : I) : Integrable (surplus f τ w) volume := by
  let c := τ-(1-(w:ℝ))
  let S := {p : I × I | w < p.2}
  have hm : MeasurableSet S := (measurableSet_Ioi (a:=w)).preimage measurable_snd
  let G (p : I × I) := max (c-n f p.swap) 0
  have hi : Integrable G volume :=
    ((integrable_const c).sub ((bn hf).comp measurable_swap).int).sup (integrable_const 0)
  have he (i : I) : surplus f τ w i = ∫ z, S.indicator G (i,z) := by
    rw [surplus,← integral_indicator measurableSet_Ioi]
    rfl
  rw [funext he]
  exact (hi.indicator hm).integral_prod_left

theorem second (hf : Measurable f) (ho : Optimal (2-2*τ) f) :
    ∀ᵐ p : I × I, τ - allCost f p.2 ≤ Removal.payoff f τ p := by
  have hh := ordered_response hf ho (fun _ => ∅) (fun _ => univ)
    MeasurableSet.empty MeasurableSet.univ
  filter_upwards [hh] with p hp
  simpa only [allCost,Removal.payoff,probReal_univ,measureReal_empty,zero_mul,zero_add,mul_one,
    setIntegral_univ,setIntegral_empty,sub_zero] using hp

def accept (f : Rule) (τ : ℝ) (w x : I) :=
  Ioi w ∩ {z | n f (z,x) < τ-(1-(w:ℝ))}

lemma accepted (hf : Measurable f) (τ : ℝ) (w x : I) :
    surplus f τ w x = (τ-(1-(w:ℝ)))*volume.real (accept f τ w x) -
      ∫ z in accept f τ w x, n f (z,x) := by
  let c := τ-(1-(w:ℝ))
  let S := {z | n f (z,x) < c}
  let g (z : I) := n f (z,x)
  have hb : Bounded g := (bn hf).comp (measurable_id.prodMk measurable_const)
  have hm : MeasurableSet S := measurableSet_lt hb.meas measurable_const
  have he (z : I) : max (c-g z) 0 = S.indicator (fun z => c-g z) z := by
    by_cases h : g z < c
    · rw [indicator_of_mem (show z ∈ S from h),max_eq_left (sub_nonneg.mpr h.le)]
    rw [indicator_of_notMem (show z ∉ S from h),max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  change (∫ z in Ioi w, max (c-g z) 0) = c*volume.real (Ioi w ∩ S) - ∫ z in Ioi w ∩ S, g z
  simp_rw [he]
  rw [setIntegral_indicator hm,integral_sub (integrable_const _) hb.int.integrableOn,
    setIntegral_const,smul_eq_mul,mul_comm]

theorem third (hf : Measurable f) (ho : Optimal (2-2*τ) f) (w : I) :
    ∀ᵐ p : I × I, τ*(1-(w:ℝ))-highCost f w p.2+surplus f τ w p.1 ≤ Removal.payoff f τ p := by
  have hm : MeasurableSet {z : (I × I) × I | z.2 ∈ accept f τ w z.1.1} :=
    (measurableSet_Ioi.preimage measurable_snd).inter
      (measurableSet_lt ((bn hf).meas.comp (measurable_snd.prodMk measurable_fst.fst))
        measurable_const)
  have hh := ordered_response hf ho (fun p => accept f τ w p.1) (fun _ => Ioi w) hm
    (measurableSet_Ioi.preimage measurable_snd)
  filter_upwards [hh] with p hp
  rw [accepted hf]
  rw [tail_len] at hp
  refine le_trans (le_of_eq ?_) hp
  unfold highCost n Y
  ring

end Colouring.Continuum.Intermediate
#print axioms Colouring.Continuum.Intermediate.third
