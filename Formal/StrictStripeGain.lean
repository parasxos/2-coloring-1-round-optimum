module

public import StrictStripeReset

@[expose] public section


/-! A03. An entire two-dimensional signed charge is bounded by the
cost of one reset. No independence of adjacent modified outputs is used. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Stripe
open Collapse (Bounded bbits)
open Hessian
variable {f : Rule} {L C R U : Table}

lemma gain_eq (hf : Measurable f) (hl : Bit L) (hu : Bit U) (hc : Bit C) (R : Table) :
    score f U C R - score f L C R =
      ∫ p : Pair, (U p-L p)*(1-D f p.1 p.2-col C p.1) := by
  have eq {A : Table} (ha : Bit A) :
      hit A (bits f) = ∫ p : Pair, A p * D f p.1 p.2 := by
    rw [hit_row ha (bbits hf)]
    simp only [Collapse.int_out hf (_, _)]
    rfl
  rw [score,score,hit_col hc hl,hit_col hc hu,eq hl,eq hu]
  have z := (col_bd hc).comp (show Measurable (Prod.fst:Pair → I) by fun_prop)
  have he (p : Pair) : (U p-L p)*(1-D f p.1 p.2-col C p.1) =
      U p-L p - (U p*D f p.1 p.2 - L p*D f p.1 p.2) -
        (col C p.1*U p-col C p.1*L p) := by ring
  simp_rw [he]
  have i₁ := hu.bd.sub hl.bd
  have i₂ := (hu.bd.mul (D_bd hf)).sub (hl.bd.mul (D_bd hf))
  have i₃ := (z.mul hu.bd).sub (z.mul hl.bd)
  erw [integral_sub (i₁.sub i₂).int i₃.int,integral_sub i₁.int i₂.int,
    integral_sub hu.bd.int hl.bd.int,integral_sub (hu.bd.mul (D_bd hf)).int
      (hl.bd.mul (D_bd hf)).int,integral_sub (z.mul hu.bd).int (z.mul hl.bd).int]
  ring

def profit (f : Rule) (y t : I) : Table := fun p =>
  (1-left f y p) * max ((t:ℝ)-D f p.1 p.2) 0

lemma profit_bd (hf : Measurable f) (y t : I) : Bounded (profit f y t) :=
  ((Bounded.const 1).sub (left_bit hf y).bd).mul (Bounded.unit
    ((measurable_const.sub (D_bd hf).meas).max measurable_const)
    (fun p => ⟨le_max_right _ _,max_le ((sub_le_self _
      (show 0 ≤ D f p.1 p.2 from measureReal_nonneg)).trans t.2.2) zero_le_one⟩))

lemma profit_nonneg (f : Rule) (y t : I) (p : Pair) : 0 ≤ profit f y t p :=
  mul_nonneg (sub_nonneg.mpr (bits_bounds f _).2) (le_max_right _ _)

lemma col_cap (hc : Bit C) (t z : I) : col (resetC C t) z ≤ 1 - (t:ℝ) := by
  have equ : (∫ x, (Ici t).indicator (1:I → ℝ) x) = 1-(t:ℝ) := by
    rw [integral_indicator_one measurableSet_Ici,measureReal_def,unitInterval.volume_Ici,
      ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2)]
  rw [← equ]
  refine integral_mono (((resetC_bit hc t).bd.comp
    (measurable_id.prodMk measurable_const)).int)
    ((integrable_const _).indicator measurableSet_Ici) ?_
  intro x
  by_cases hx : x < t
  · rw [indicator_of_notMem (show x ∉ Ici t from hx.not_ge)]
    simp [resetC,hx]
  rw [indicator_of_mem (show x ∈ Ici t from le_of_not_gt hx)]
  rcases hc.bit (x,z) with h|h <;> simp [resetC,hx,h]

open Classical in
theorem profit_le (hf : Measurable f) (h : Tree.Best 1 (event f)) (t : I) :
    ∀ᵐ y : I, (∫ p, profit f y t p) ≤ ∫ b in Iio t, excess f b y := by
  filter_upwards [h.clone_constant (event_meas hf)] with y hy
  let S := {p : Pair | D f p.1 p.2 < (t:ℝ)}
  have hs : MeasurableSet S := measurableSet_lt (D_bd hf).meas measurable_const
  let U := S.piecewise (fun _ => (1:ℝ)) (left f y)
  have hl := left_bit hf y
  have hu : Bit U := choose_bit hl hs (Or.inr rfl)
  let C := resetC (center f y) t
  let R := resetR (right f y) t
  have hc : Bit C := resetC_bit (center_bit hf y) t
  have hr : Bit R := resetR_bit (right_bit hf y) t
  rw [← reset_cost hf,score_orig hf,hy,mul_one]
  refine le_trans ?_ (sub_le_sub_right (score_top hf h hu hc hr) (score f (left f y) C R))
  rw [gain_eq hf hl hu hc]
  apply integral_mono (profit_bd hf y t).int
    ((hu.bd.sub hl.bd).mul (((Bounded.const 1).sub (D_bd hf)).sub
      ((col_bd hc).comp measurable_fst))).int
  intro p
  dsimp only [U,profit]
  by_cases hp : p ∈ S
  · rw [piecewise_eq_of_mem _ _ _ hp,max_eq_left (sub_nonneg.mpr ((show D f p.1 p.2 < (t:ℝ) from hp).le))]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (bits_bounds f _).2)
    change _ ≤ 1 - D f p.1 p.2 - col C p.1
    have e : col C p.1 ≤ 1-(t:ℝ) := col_cap (center_bit hf y) _ _
    linarith only [e]
  rw [piecewise_eq_of_notMem _ _ _ hp,max_eq_right (sub_nonpos.mpr (le_of_not_gt hp)),mul_zero,
    sub_self,zero_mul]

#print axioms profit_le
end Colouring.Continuum.Stripe
