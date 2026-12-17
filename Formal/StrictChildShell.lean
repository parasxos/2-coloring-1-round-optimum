module

public import StrictChildChord

@[expose] public section


/-!
E05. A shell estimate retaining both discarded exterior penalties.
The shell may have any probability law on its remaining ranks.
-/
open MeasureTheory Set Filter
noncomputable section
namespace Colouring.Sharp.Child

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private lemma affine_chord {z u v a c : ℝ} (hz : 1 ≤ z)
    (hu : 0 ≤ u) (huc : u ≤ c) (hc : c ≤ 1) (ha : 0 ≤ a) (hav : a ≤ v) :
    a - z*(a*c) + max (z*c-1) 0*a ≤ v*slope z u*(1-c) := by
  have hv := ha.trans hav
  rcases le_or_gt 1 (z*c) with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [mul_nonneg (mul_nonneg hv (slope_nonneg (z:=z) (huc.trans hc))) (sub_nonneg.mpr hc)]
  have he : 0 < 1-u := sub_pos.mpr
    (huc.trans_lt ((le_mul_of_one_le_left (hu.trans huc) hz).trans_lt h))
  rw [max_eq_right (sub_nonpos.mpr h.le),zero_mul,add_zero]
  calc
    _ ≤ v*(1-z*c) := by linarith only [mul_le_mul_of_nonneg_right hav (sub_nonneg.mpr h.le)]
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hv
      unfold slope
      rw [div_mul_eq_mul_div,le_div_iff₀ he]
      exact le_trans (by linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr huc)] :
        (1-z*c)*(1-u) ≤ (1-z*u)*(1-c))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hc))

def charge (z : ℝ) (a c : X → ℝ) (x : X) := max (z*c x-1) 0*a x

lemma integrated {u v z : ℝ} {a c : X → ℝ}
    (hz : 1 ≤ z) (hu : 0 ≤ u) (hv : v ≤ 1)
    (ha : Integrable a μ) (hc : Integrable c μ)
    (ha' : ∀ x, a x ∈ Icc 0 v) (hc' : ∀ x, c x ∈ Icc u 1) :
    (∫ x, a x ∂μ) - z*(∫ x, a x*c x ∂μ) + (∫ x, charge z a c x ∂μ) ≤
      v*slope z u*(1 - ∫ x, c x ∂μ) := by
  have h₀ : ∀ᵐ x ∂μ, ‖a x‖ ≤ 1 := Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (ha' x).1]; exact (ha' x).2.trans hv
  have hac : Integrable (fun x => a x*c x) μ := hc.bdd_mul ha.aestronglyMeasurable h₀
  have hd : Integrable (charge z a c) μ :=
    (((hc.const_mul z).sub (integrable_const 1)).sup (integrable_const 0)).mul_bdd
      ha.aestronglyMeasurable h₀
  have e := integral_mono ((ha.sub (hac.const_mul z)).add hd)
    (((integrable_const 1).sub hc).const_mul (v*slope z u))
    (fun x => affine_chord hz hu (hc' x).1 (hc' x).2 (ha' x).1 (ha' x).2)
  erw [integral_add (ha.sub (hac.const_mul z)) hd,integral_sub ha (hac.const_mul z),
    integral_const_mul,integral_const_mul,integral_sub (integrable_const 1) hc,
    integral_const,probReal_univ,one_smul] at e
  exact e

structure Shell (X : Type*) [MeasurableSpace X] where
  A : X → X → ℝ
  B : X → X → ℝ
  C : X → X → ℝ
  U : X → ℝ
  V : X → ℝ
  hA : Measurable (Function.uncurry A)
  hB : Measurable (Function.uncurry B)
  hC : Measurable (Function.uncurry C)
  hU : Measurable U
  hV : Measurable V
  A' : ∀ x y, A x y ∈ Icc (0:ℝ) 1
  B' : ∀ x y, B x y ∈ Icc (0:ℝ) 1
  C' : ∀ x y, C x y ∈ Icc (0:ℝ) 1
  U' : ∀ x, U x ∈ Icc (0:ℝ) 1
  V' : ∀ x, V x ∈ Icc (0:ℝ) 1
  AV : ∀ x y, A x y ≤ V y
  CU : ∀ x y, C x y ≤ U y
  UB : ∀ x y, U y ≤ B y x
  VB : ∀ x y, V y ≤ B x y

namespace Shell
variable (S : Shell X) (ν : Measure X)

def u := ∫ x, S.U x ∂ν
def v := ∫ x, S.V x ∂ν
def left (x : X) := ∫ y, S.A x y ∂ν
def right (x : X) := ∫ y, S.C x y ∂ν
def col (x : X) := ∫ y, S.B y x ∂ν
def row (x : X) := ∫ y, S.B x y ∂ν
def missing := 1-∫ x, S.row ν x ∂ν
def charges (z : ℝ) := (∫ x, charge z (S.left ν) (S.col ν) x ∂ν) +
  ∫ x, charge z (S.right ν) (S.row ν) x ∂ν
def deficit (z : ℝ) := S.missing ν - ((∫ x, S.left ν x ∂ν)+(∫ x, S.right ν x ∂ν)) +
  z*((∫ x, S.left ν x*S.col ν x ∂ν)+(∫ x, S.right ν x*S.row ν x ∂ν))

variable [IsProbabilityMeasure ν]

lemma row_bounds (x : X) : S.row ν x ∈ Icc (S.v ν) 1 :=
  col_box S.hB S.hV S.B' S.V' S.VB x
lemma col_bounds (x : X) : S.col ν x ∈ Icc (S.u ν) 1 :=
  col_box (f:=fun x y => S.B y x) (S.hB.comp measurable_swap) S.hU
    (fun _ _ => S.B' _ _) S.U' S.UB x
lemma left_bounds (x : X) : S.left ν x ∈ Icc 0 (S.v ν) :=
  row_box S.hA S.hV S.A' S.V' S.AV x
lemma right_bounds (x : X) : S.right ν x ∈ Icc 0 (S.u ν) :=
  row_box S.hC S.hU S.C' S.U' S.CU x
lemma col_eq : (∫ x, S.col ν x ∂ν) = ∫ x, S.row ν x ∂ν :=
  (integral_integral_swap (pair_integrable S.hB S.B')).symm
lemma u_bounds : S.u ν ∈ Icc 0 1 :=
  mean_box (Integrable.of_bound S.hU.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (S.U' x).1]; exact (S.U' x).2)) S.U'
lemma v_bounds : S.v ν ∈ Icc 0 1 :=
  mean_box (Integrable.of_bound S.hV.aestronglyMeasurable 1 (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (S.V' x).1]; exact (S.V' x).2)) S.V'
lemma row_int : Integrable (S.row ν) ν :=
  (pair_integrable S.hB S.B').integral_prod_left
lemma col_int : Integrable (S.col ν) ν :=
  (pair_integrable (f:=fun x y => S.B y x) (S.hB.comp measurable_swap)
    (fun _ _ => S.B' _ _)).integral_prod_left
lemma nonneg : 0 ≤ S.missing ν :=
  sub_nonneg.mpr (mean_box (S.row_int ν) (S.row_bounds ν)).2
lemma charges_nonneg (z : ℝ) : 0 ≤ S.charges ν z := add_nonneg
  (integral_nonneg (fun x => mul_nonneg (le_max_right _ _) (S.left_bounds ν x).1))
  (integral_nonneg (fun x => mul_nonneg (le_max_right _ _) (S.right_bounds ν x).1))

theorem combined {z : ℝ} (hz : 1 ≤ z) :
    (1-(S.v ν*slope z (S.u ν)+S.u ν*slope z (S.v ν)))*S.missing ν +
      S.charges ν z ≤ S.deficit ν z := by
  have il : Integrable (S.left ν) ν := (pair_integrable S.hA S.A').integral_prod_left
  have ir : Integrable (S.right ν) ν := (pair_integrable S.hC S.C').integral_prod_left
  have l := integrated hz (S.u_bounds ν).1 (S.v_bounds ν).2 il (S.col_int ν)
    (S.left_bounds ν) (S.col_bounds ν)
  have r := integrated hz (S.v_bounds ν).1 (S.u_bounds ν).2 ir (S.row_int ν)
    (S.right_bounds ν) (S.row_bounds ν)
  rw [S.col_eq ν] at l
  unfold charges deficit
  unfold missing
  linarith only [l,r]

theorem triangle {z b : ℝ} (hz : 1.21 ≤ z)
    (hbu : S.u ν ≤ 1-b) (hbv : S.v ν ≤ 1-b) (hb : 1/z ≤ 1-b) :
    b*S.missing ν + S.charges ν z ≤ S.deficit ν z := by
  have h := slopes_le hz (S.u_bounds ν).1 (S.v_bounds ν).1
    (S.u_bounds ν).2 (S.v_bounds ν).2 hbu hbv hb
  exact (add_le_add (mul_le_mul_of_nonneg_right (by linarith only [h]) (S.nonneg ν))
    le_rfl).trans (S.combined ν (by linarith))

end Shell
#print axioms Shell.triangle
end Colouring.Sharp.Child
