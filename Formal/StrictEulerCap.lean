module

public import StrictEulerProduct

@[expose] public section


/-! R10. Cap the integrated left deficit by the common budget, including the zero-budget case. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


include c
lemma i_pos : 0 < i₀ g l := sub_pos.mpr c.left
lemma j_pos : 0 < j₀ g l := by unfold j₀;linarith only [c.right]

include a
lemma d_pos : 0<Large.gap g := sub_pos.mpr (by rw [a.t_eq,a.q_eq];exact a.active.proj.less)
lemma h_pos : 0<height g l+Large.gap g := add_pos c.pos (d_pos a c)
lemma E_pos : 0≤E g l := sub_nonneg.mpr (missing_bound a
  (show edge g<σ l from show (edge g:ℝ)<σ l from sub_pos.mp c.pos))

include b
lemma A_budget {S:ℝ} (hs:S*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hα:height g l+Large.gap g≤α g l) :
    i₀ g l*A₀ g l ≤ W₀ g l S := by
  let V := i₀ g l*j₀ g l*(u g-α g l-β g l)-u g*height g l*(height g l+Large.gap g)
  have he := fund a b c hs hα
  have he' := fund a b c (S:=0) (by rw [zero_mul];exact
    (mul_pos a.active.bpos (sub_pos.mpr c.width)).le) hα
  have hb : 0≤B₀ g l := by
    refine integral_nonneg_of_ae ?_
    rw [EventuallyLE,ae_restrict_iff' (H_meas _ _ _)]
    filter_upwards [right_range a b c] with x hx h
    exact (hx h).1
  have hp := product a b c
  have hk := K_pos a c
  have ht : W₀ g l 0=V := by unfold W₀ Euler.rawW V i₀ j₀;ring
  rw [ht] at he'
  refine le_trans (budget_scalar c.pos (d_pos a c).le (i_pos c) (j_pos c) hk rfl rfl rfl
    (size_A a b c) (size_B a b c) hb (min_le_right (W₀ g l S) V) ?_) (min_le_left _ _)
  linarith only [hp,mul_le_mul_of_nonneg_left (le_min he he') hk.le]

abbrev U₀ (g:Rule) (l:I) (S:ℝ) := W₀ g l S/(i₀ g l*j₀ g l)

lemma A_cap {S:ℝ} (hs:S*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hα:height g l+Large.gap g≤α g l) :
    A₀ g l ≤ j₀ g l * U₀ g l S := by
  apply le_of_mul_le_mul_left _ (i_pos c)
  rw [← mul_assoc,U₀,mul_div_cancel₀ _ (mul_pos (i_pos c) (j_pos c)).ne']
  exact A_budget a b c hs hα

#print axioms A_cap


end Colouring.Continuum.Residual.Arms
