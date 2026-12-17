module

public import Mathlib

@[expose] public section


/-!
Sharp shell bound from reports/sharp-shell.md. The row and column
fractions need only be lower bounds on the full rows and columns. This
avoids measurable selections and works for any remaining seed law.
-/

open MeasureTheory
namespace Colouring.Sharp
noncomputable section

private def slope (k u : ℝ) : ℝ := max (1 - k*u) 0 / (1 - u)

private theorem slope_nonneg {k u : ℝ} (hu : u ≤ 1) : 0 ≤ slope k u :=
  div_nonneg (le_max_right _ _) (sub_nonneg.mpr hu)

private theorem slope_le {k u : ℝ} (hk : 9/8 ≤ k) (hu : 0 ≤ u) (hu' : u ≤ 1) :
    slope k u ≤ 1 := by
  rcases hu'.eq_or_lt with rfl | h
  · simp [slope]
  refine (div_le_iff₀ (by linarith : 0 < 1-u)).mpr (max_le ?_ ?_)
  · nlinarith
  · linarith

private theorem chord {k u v a c : ℝ} (hk : 9/8 ≤ k)
    (hu : 0 ≤ u) (huc : u ≤ c) (hc : c ≤ 1) (ha : 0 ≤ a) (hav : a ≤ v) :
    a - k*(a*c) ≤ v*slope k u*(1-c) := by
  have hv := ha.trans hav
  have hu' := huc.trans hc
  by_cases hn : 1 - k*c ≤ 0
  · exact le_trans (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hn] :
      a - k*(a*c) ≤ 0)
      (mul_nonneg (mul_nonneg hv (slope_nonneg hu')) (sub_nonneg.mpr hc))
  have h : 0 < 1-u := by nlinarith
  calc
    _ ≤ v*(1-k*c) := by nlinarith
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hv
      unfold slope
      rw [div_mul_eq_mul_div, le_div_iff₀ h]
      exact le_trans (by nlinarith : (1-k*c)*(1-u) ≤ (1-k*u)*(1-c))
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hc))

private theorem polynomial {u v : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hv : 0 ≤ v) (hv' : v ≤ 1) :
    v*(1-9/8*u)*(1-v) + u*(1-9/8*v)*(1-u) ≤ (1-u)*(1-v) := by
  by_cases h : 0 ≤ 10-9*(u+v)
  · linarith only [sq_nonneg (1-u-v), mul_nonneg (mul_nonneg hu hv) h]
  · linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (u-v)) (lt_of_not_ge h).le,
      mul_nonneg (by linarith : 0 ≤ 2-(u+v)) (sq_nonneg (4-3*(u+v)))]

private theorem slopes_lt {k u v : ℝ} (hk : 9/8 < k) (hu : 0 ≤ u) (hu' : u < 1)
    (hv : 0 ≤ v) (hv' : v < 1) :
    v*slope k u + u*slope k v < 1 := by
  by_cases ht : 1-k*u ≤ 0
  · have h : slope k u = 0 := by simp [slope, max_eq_right ht]
    rw [h]
    nlinarith [slope_le hk.le hv hv'.le]
  by_cases hs : 1-k*v ≤ 0
  · have h : slope k v = 0 := by simp [slope, max_eq_right hs]
    rw [h]
    nlinarith [slope_le hk.le hu hu'.le]
  rcases hu.eq_or_lt with h | hp
  · rw [← h]
    nlinarith [slope_le hk.le (le_refl 0) zero_le_one]
  rcases hv.eq_or_lt with h | hq
  · rw [← h]
    nlinarith [slope_le hk.le (le_refl 0) zero_le_one]
  unfold slope
  rw [max_eq_left (le_of_not_ge ht), max_eq_left (le_of_not_ge hs),
    ← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ (by linarith : 1-u ≠ 0)
      (by linarith : 1-v ≠ 0), div_lt_iff₀ (by positivity)]
  have he := mul_pos (mul_pos (mul_pos (sub_pos.mpr hk) hp) hq)
    (by linarith : 0 < 2-u-v)
  linarith only [he, polynomial hu hu'.le hv hv'.le]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

private theorem mean_mono {f g : X → ℝ} (_hf : Measurable f) (hg : Measurable g)
    (hl : ∀ x, 0 ≤ f x) (hu : ∀ x, g x ≤ 1) (h : ∀ x, f x ≤ g x) :
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall hl) _
    (Filter.Eventually.of_forall h)
  exact Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs, abs_of_nonneg ((hl x).trans (h x))] using hu x)

private theorem mean_le_one {f : X → ℝ} (hf : Measurable f) (hl : ∀ x, 0 ≤ f x)
    (hu : ∀ x, f x ≤ 1) : (∫ x, f x ∂μ) ≤ 1 := by
  simpa using mean_mono (μ := μ) hf (g := fun _ => 1) measurable_const hl
    (fun _ => le_rfl) hu

theorem pair_integrable {f : X → X → ℝ} (hf : Measurable (Function.uncurry f))
    (hf' : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1) :
    Integrable (Function.uncurry f) (μ.prod μ) :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ Function.uncurry f x from (hf' x.1 x.2).1)]
    exact (hf' _ _).2)

private theorem integrated_chord {u v k : ℝ} {a c : X → ℝ}
    (hk : 9/8 ≤ k) (hu : 0 ≤ u) (hv : v ≤ 1)
    (ha : Integrable a μ) (hc : Integrable c μ)
    (ha' : ∀ x, a x ∈ Set.Icc 0 v) (hc' : ∀ x, c x ∈ Set.Icc u 1) :
    (∫ x, a x ∂μ) - k*(∫ x, a x * c x ∂μ) ≤
      v*slope k u*(1 - ∫ x, c x ∂μ) := by
  have hac : Integrable (fun x => a x * c x) μ :=
    Integrable.of_bound (ha.aestronglyMeasurable.mul hc.aestronglyMeasurable) 1
      (Filter.Eventually.of_forall fun x => by
        have hx := hu.trans (hc' x).1
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha' x).1 hx)]
        exact (mul_le_of_le_one_left hx ((ha' x).2.trans hv)).trans (hc' x).2)
  have he := integral_mono (ha.sub (hac.const_mul k))
    (((integrable_const 1).sub hc).const_mul (v*slope k u))
    (fun x => chord hk hu (hc' x).1 (hc' x).2 (ha' x).1 (ha' x).2)
  simp only [Pi.sub_apply, integral_sub ha (hac.const_mul k), integral_const_mul,
    integral_sub (integrable_const 1) hc, integral_const, probReal_univ, one_smul] at he
  exact he

theorem mean_box {a : X → ℝ} (ha : Integrable a μ) {l r : ℝ}
    (h : ∀ x, a x ∈ Set.Icc l r) : (∫ x, a x ∂μ) ∈ Set.Icc l r := by
  constructor
  · simpa using integral_mono (integrable_const l) ha (fun x => (h x).1)
  · simpa using integral_mono ha (integrable_const r) (fun x => (h x).2)

private theorem chord_bound {u v : ℝ} {a c e r : X → ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : Integrable a μ) (hc : Integrable c μ) (he : Integrable e μ) (hr : Integrable r μ)
    (ha' : ∀ x, a x ∈ Set.Icc 0 v) (hc' : ∀ x, c x ∈ Set.Icc u 1)
    (he' : ∀ x, e x ∈ Set.Icc 0 u) (hr' : ∀ x, r x ∈ Set.Icc v 1)
    (hs : (∫ x, c x ∂μ) = ∫ x, r x ∂μ)
    {k : ℝ} (hk : 9/8 < k) :
    (∫ x, a x ∂μ) + (∫ x, e x ∂μ) - k*((∫ x, a x * c x ∂μ) + ∫ x, e x * r x ∂μ) ≤
      1 - ∫ x, r x ∂μ ∧
    ((∫ x, r x ∂μ) < 1 →
      (∫ x, a x ∂μ) + (∫ x, e x ∂μ) - k*((∫ x, a x * c x ∂μ) + ∫ x, e x * r x ∂μ) <
      1 - ∫ x, r x ∂μ) := by
  have hc'' := mean_box hc hc'
  rw [hs] at hc''
  have hr'' := mean_box hr hr'
  have hy := integrated_chord hk.le hu (hr''.1.trans hr''.2) ha hc ha' hc'
  rw [hs] at hy
  have hz := integrated_chord hk.le hv (hc''.1.trans hc''.2) he hr he' hr'
  rcases hr''.2.eq_or_lt with h | h
  · rw [h] at hy hz ⊢
    constructor
    · linarith
    · intro hh; linarith
  have hh := mul_lt_mul_of_pos_right
    (slopes_lt hk hu (hc''.1.trans_lt h) hv (hr''.1.trans_lt h)) (sub_pos.mpr h)
  constructor
  · linarith
  · intro h0; linarith

/-- Sharp upper bound on the shell excess, and equality only for the ordinary
minimum shell at prices strictly above the cutoff. The last argument counts
only the two collision terms with an interior minimum. -/
def ShellBound (A B C L : ℝ) : Prop :=
  A+B+C-1 ≤ (9/8)*L ∧
  ∀ k : ℝ, 9/8 < k → k*L ≤ A+B+C-1 → A = 0 ∧ B = 1 ∧ C = 0

private theorem close_bound {A B C L : ℝ} (ha : 0 ≤ A) (hb : B ≤ 1) (hc : 0 ≤ C)
    (hl : 0 ≤ L)
    (h : ∀ k : ℝ, 9/8 < k → A + C - k*L ≤ 1 - B ∧ (B < 1 → A + C - k*L < 1 - B)) :
    ShellBound A B C L := by
  have hw : A+B+C-1 ≤ (9/8)*L := by
    by_contra! h'
    rcases hl.eq_or_lt with hh | hh
    · have he := (h 2 (by norm_num)).1
      rw [← hh] at he h'
      linarith
    have hs : 9/8 < (A+B+C-1)/L := (lt_div_iff₀ hh).mpr h'
    obtain ⟨k,hk,hk'⟩ := exists_between hs
    linarith [(lt_div_iff₀ hh).mp hk', (h k hk).1]
  refine ⟨hw, ?_⟩
  intro k hk he
  have heq : B = 1 := hb.antisymm (le_of_not_gt (fun h' => by linarith [(h k hk).2 h']))
  have heq' : L = 0 := by nlinarith
  rw [heq, heq'] at hw
  exact ⟨by linarith, heq, by linarith⟩

theorem row_box {f : X → X → ℝ} {g : X → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable g)
    (hf' : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1) (hg' : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x y, f x y ≤ g y) (x : X) :
    (∫ y, f x y ∂μ) ∈ Set.Icc 0 (∫ y, g y ∂μ) :=
  ⟨integral_nonneg (fun y => (hf' x y).1), mean_mono
    (hf.comp (measurable_const.prodMk measurable_id)) hg (fun y => (hf' x y).1)
      (fun y => (hg' y).2) (h x)⟩

theorem col_box {f : X → X → ℝ} {g : X → ℝ}
    (hf : Measurable (Function.uncurry f)) (hg : Measurable g)
    (hf' : ∀ x y, f x y ∈ Set.Icc (0:ℝ) 1) (hg' : ∀ x, g x ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ x y, g y ≤ f x y) (x : X) :
    (∫ y, f x y ∂μ) ∈ Set.Icc (∫ y, g y ∂μ) 1 := by
  have hm : Measurable (f x) := hf.comp (measurable_const.prodMk measurable_id)
  exact ⟨mean_mono hg hm (fun y => (hg' y).1) (fun y => (hf' x y).2) (h x),
    mean_le_one hm (fun y => (hf' x y).1) (fun y => (hf' x y).2)⟩

/-- The row and column estimates apply to the exterior sections A and C
written with the centre as first argument in both cases. -/
theorem degree_shell {A B C : X → X → ℝ} {U V : X → ℝ}
    (hA : Measurable (Function.uncurry A)) (hB : Measurable (Function.uncurry B))
    (hC : Measurable (Function.uncurry C)) (hU : Measurable U) (hV : Measurable V)
    (hA' : ∀ x y, A x y ∈ Set.Icc (0:ℝ) 1) (hB' : ∀ x y, B x y ∈ Set.Icc (0:ℝ) 1)
    (hC' : ∀ x y, C x y ∈ Set.Icc (0:ℝ) 1) (hU' : ∀ x, U x ∈ Set.Icc (0:ℝ) 1)
    (hV' : ∀ x, V x ∈ Set.Icc (0:ℝ) 1)
    (hAV : ∀ x y, A x y ≤ V y) (hCU : ∀ x y, C x y ≤ U y)
    (hUB : ∀ x y, U y ≤ B y x) (hVB : ∀ x y, V y ≤ B x y) :
    ShellBound (∫ x, ∫ y, A x y ∂μ ∂μ) (∫ x, ∫ y, B x y ∂μ ∂μ)
      (∫ x, ∫ y, C x y ∂μ ∂μ)
      ((∫ x, (∫ y, A x y ∂μ)*(∫ z, B z x ∂μ) ∂μ) +
        ∫ x, (∫ y, C x y ∂μ)*(∫ z, B x z ∂μ) ∂μ) := by
  have hD : Measurable (Function.uncurry (fun x y => B y x)) := hB.comp measurable_swap
  have ha := (pair_integrable (μ := μ) hA hA').integral_prod_left
  have hc := (pair_integrable (μ := μ) hC hC').integral_prod_left
  have hb := pair_integrable (μ := μ) hB hB'
  have hd := (pair_integrable (μ := μ) hD (fun x y => hB' y x)).integral_prod_left
  have hu : 0 ≤ ∫ x, U x ∂μ := integral_nonneg (fun x => (hU' x).1)
  have hv : 0 ≤ ∫ x, V x ∂μ := integral_nonneg (fun x => (hV' x).1)
  have h1 := row_box (μ := μ) hA hV hA' hV' hAV
  have h2 := row_box (μ := μ) hC hU hC' hU' hCU
  have h3 := col_box (μ := μ) hD hU (fun x y => hB' y x) hU' hUB
  have h4 := col_box (μ := μ) hB hV hB' hV' hVB
  apply close_bound (mean_box ha h1).1 (mean_box hb.integral_prod_left h4).2 (mean_box hc h2).1
  · exact add_nonneg
      (integral_nonneg (fun x => mul_nonneg (h1 x).1 (hu.trans (h3 x).1)))
      (integral_nonneg (fun x => mul_nonneg (h2 x).1 (hv.trans (h4 x).1)))
  · intro k hk
    exact chord_bound hu hv ha hd hc hb.integral_prod_left h1 h3 h2 h4
      (integral_integral_swap hb).symm hk

/-- At fixed minimum t of the seeds, with other ranks drawn iid
from any probability law on ranks above t, the excess of the three
mean placements over one is bounded by 9/8 times the two interior
collision placements. The pair of exterior collisions is unnecessary.
This applies directly to the real indicator of a compressed rule.
The map j allows the remaining seeds to live on a subinterval. -/
theorem least_seed_shell {Y : Type*} [Preorder Y] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {j : X → Y} (hj : Measurable j) (t : Y) (ht : ∀ x, t ≤ j x)
    {f : Y × Y × Y → ℝ} (hf : Measurable f) (hf' : ∀ p, f p ∈ Set.Icc (0:ℝ) 1)
    (halt : ∀ ⦃a b c d e g : Y⦄, a ≤ d → e ≤ b → c ≤ g → f (a,b,c) ≤ f (d,e,g)) :
    ShellBound
      (∫ x, ∫ y, f (t,j x,j y) ∂μ ∂μ)
      (∫ x, ∫ y, f (j x,t,j y) ∂μ ∂μ)
      (∫ x, ∫ y, f (j y,j x,t) ∂μ ∂μ)
      ((∫ x, ∫ y, ∫ z, f (t,j x,j y) * f (j z,t,j x) ∂μ ∂μ ∂μ) +
       ∫ x, ∫ y, ∫ z, f (j y,j x,t) * f (j x,t,j z) ∂μ ∂μ ∂μ) := by
  simp only [integral_const_mul, integral_mul_const]
  exact degree_shell (μ := μ)
    (A := fun x y => f (t,j x,j y)) (B := fun x y => f (j x,t,j y))
    (C := fun x y => f (j y,j x,t))
    (U := fun x => f (j x,t,t)) (V := fun x => f (t,t,j x))
    (by unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop)
    (by unfold Function.uncurry; fun_prop)
    (by fun_prop) (by fun_prop)
    (fun _ _ => hf' _) (fun _ _ => hf' _) (fun _ _ => hf' _)
    (fun _ => hf' _) (fun _ => hf' _)
    (fun x _ => halt le_rfl (ht x) le_rfl) (fun x _ => halt le_rfl (ht x) le_rfl)
    (fun x _ => halt le_rfl le_rfl (ht x)) (fun x _ => halt (ht x) le_rfl le_rfl)

end
end Colouring.Sharp
