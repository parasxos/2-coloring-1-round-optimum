module

public import LargeSplit

@[expose] public section


/-! A12. Exact integration of all four collision terms, without any
optimality assumption on the intermediate restrictions. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Hessian Strip Colouring.Tree
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {r w x : I}

variable {A B C : Slice} {a : I}

lemma front (hg : Measurable g) (ha : Bounded A) (hc : Bounded C) (w : I) :
    (∫ x in Ioo (small g) w, left g w A C x) =
    (1-2*t g)*plane (small g) w A - contact (small g) w C A -
      plane (small g) w (A * forward g w) := by
  let a := small g
  have i := row_bd ha a w
  have j := (col_bd hc a w).mul i
  have k := row_bd (ha.mul (forward_bd hg w)) a w
  erw [contact,plane,plane,← integral_const_mul,
    ← integral_sub (i.int.integrableOn.const_mul _) j.int.integrableOn,
    ← integral_sub ((i.int.integrableOn.const_mul _).sub j.int.integrableOn) k.int.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro x _
  simp only [left,a,small,sub_mul,Pi.sub_apply]
  rfl

lemma back (hg : Measurable g) (hc : Bounded C) (hb : Bounded B) (w : I) :
    (∫ x in Ioo (small g) w, right g w C B x) =
    (1-2*t g)*plane (small g) w B - contact (small g) w B C -
      plane (small g) w (B * backward g w) := by
  let a := small g
  have i := col_bd hb a w
  have j := i.mul (row_bd hc a w)
  have k := col_bd (hb.mul (backward_bd hg w)) a w
  erw [contact,plane_col hb,plane_col (hb.mul (backward_bd hg w)),← integral_const_mul,
    ← integral_sub (i.int.integrableOn.const_mul _) j.int.integrableOn,
    ← integral_sub ((i.int.integrableOn.const_mul _).sub j.int.integrableOn) k.int.integrableOn]
  refine setIntegral_congr_fun measurableSet_Ioo ?_
  intro x _
  simp only [right,a,small,Pi.sub_apply,mul_comm,mul_sub]
  rfl

lemma actual_eq (hg : Measurable g) (w : I) :
    actual g w = (1-2*t g)*face₃ (small g) (U g) w - face₄ (small g) (UU g) w := by
  rw [split_M hg,split_J hg]
  change directed g w (fst₃ g w) (mid₃ g w) (end₃ g w) = _
  rw [directed,front hg (fst_bd hg w) (mid_bd' hg w),back hg (mid_bd' hg w) (end_bd hg w)]
  change (1-2*t g)*plane (small g) w (mid₃ g w) + _ + _ = _
  ring

lemma three_bd (hg : Measurable g) :
    Bounded (face₃ (small g) (U g)) :=
  bd₃ (F:=fun _ : I => U g) ((U_bd hg).comp measurable_snd) measurable_id _

lemma actual_int (hg : Measurable g) : Integrable (actual g) volume := by
  rw [funext (actual_eq hg)]
  exact ((three_bd hg).int.const_mul _).sub (bd₄ (UU_bd hg) _).int

lemma score_integral (hg : Measurable g) (w : I) :
    score g g w = ∫ y in Ioo (small g) w, actual g y := by
  rw [score,total_M hg,total_J hg,funext (actual_eq hg),
    integral_sub ((three_bd hg).int.const_mul _).integrableOn (bd₄ (UU_bd hg) _).int.integrableOn,
    integral_const_mul]

theorem score_interval (hg : Measurable g) (ha : small g ≤ a) (hw : a ≤ w) :
    score g g w = score g g a + ∫ y in Ioo a w, actual g y := by
  rw [score_integral hg,score_integral hg,split_interval (actual_int hg) ha hw]

#print axioms score_interval
end Colouring.Continuum.Large
