module

public import SharpLargeSubstitute
public import Removal

@[expose] public section


/-! A12 §6. Integrating a sum of single-rank substitutions.
An optimal rule's centered payoff has zero summed marginal.
The same is true after substitution of any regular rank. -/
open Set MeasureTheory Filter
open scoped unitInterval Topology
noncomputable section
namespace Colouring.Continuum.Large
open Colouring.Tree
open Collapse (Bounded)

variable {h : Rule} {l r x : I} {F : Q → ℝ}

def put (i : Fin 4) (x : I) (v : Q) : Q := Function.update v i x
def replaceOne (l r x : I) (i : Fin 4) (v : Q) := put i (upd l r x (v i)) v
def delta (l r x : I) (F : Q → ℝ) (i : Fin 4) (v : Q) := F (replaceOne l r x i v) - F v
def changeSum (l r x : I) (F : Q → ℝ) (v : Q) := ∑ i:Fin 4, delta l r x F i v

lemma put_meas (i : Fin 4) (x : I) : Measurable (put i x) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j=i
  · subst j
    simp [put,measurable_const]
  simp [put,h,measurable_pi_apply]

lemma put_slot (i : Fin 4) (F : Q → ℝ) (x y : I) :
    slot (fun v => F (put i x v)) i y = slot F i x := by
  unfold slot
  apply integral_congr_ae
  filter_upwards with v
  congr 1
  funext j
  fin_cases i <;> fin_cases j <;> rfl

lemma delta_eq (l r x : I) (F : Q → ℝ) (i : Fin 4) :
    delta l r x F i =
      fun v => Removal.marginal (Y l r) (fun u => F (put i x u)) i v -
        Removal.marginal (Y l r) F i v := by
  funext v
  by_cases hp : v i∈Y l r
  · simp [delta,replaceOne,upd,Removal.marginal,Removal.mask,hp]
  simp [delta,replaceOne,upd,Removal.marginal,Removal.mask,hp,put]

lemma delta_int (hF : Bounded F) (l r x : I) (i:Fin 4) :
    Integrable (delta l r x F i) volume := by
  rw [delta_eq]
  exact (Removal.marginal_int (hF.comp (put_meas i x)).int measurableSet_Ioo i).sub
    (Removal.marginal_int hF.int measurableSet_Ioo i)

lemma delta_integral (hF : Bounded F) (l r x : I) (i:Fin 4) :
    (∫ v, delta l r x F i v) =
      volume.real (Y l r)*slot F i x - ∫ y in Y l r, slot F i y := by
  have hw := (hF.comp (put_meas i x)).int
  rw [delta_eq,integral_sub (Removal.marginal_int hw measurableSet_Ioo i)
    (Removal.marginal_int hF.int measurableSet_Ioo i)]
  unfold Removal.marginal Removal.mask
  rw [← slot_integral hw measurableSet_Ioo,← slot_integral hF.int measurableSet_Ioo]
  simp_rw [put_slot]
  rw [setIntegral_const,smul_eq_mul]

lemma field_bounded (hm : Measurable h) : Bounded (field 1 (event h)) := by
  have he := event_meas hm
  exact (((((Bounded.const 1).mul (Bounded.one.indicator (MeasurableSet.univ.prod he))).sub
    (Bounded.one.indicator (both_meas he))).sub (Bounded.const _)).comp order4_pres.measurable)

lemma sum_zero (hm : Measurable h) (ho : Optimal 0 h)
    (hx : insertion 1 (event h) x = 0) (l r : I) :
    (∫ v, changeSum l r x (field 1 (event h)) v) = 0 := by
  have hb := field_bounded hm
  have hi := (Strip.Split.best hm ho).insertion_zero (event_meas hm)
  have he : (∫ y in Y l r, insertion 1 (event h) y) = 0 :=
    integral_eq_zero_of_ae (ae_restrict_of_ae hi)
  unfold insertion at he hx
  rw [integral_finsetSum _ (fun i _ => (slot_int hb.int i).integrableOn)] at he
  unfold changeSum
  rw [integral_finsetSum _ (fun i _ => delta_int hb l r x i)]
  simp_rw [delta_integral hb]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hx,he,mul_zero,sub_zero]

#print axioms sum_zero
end Colouring.Continuum.Large
