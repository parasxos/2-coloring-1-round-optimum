module

public import StrictEulerBudget

@[expose] public section


/-! W02. The second deficit is bounded by the same budget using the full product estimate. -/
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


abbrev supportU (g:Rule) (l:I) := u g+2*height g l-α g l-β g l
include a c
lemma U_pos : 0<supportU g l := by unfold supportU;linarith only [c.total,c.pos]
lemma U_lt : supportU g l < K₀ g l := by unfold supportU K₀ Euler.rawK;linarith only [d_pos a c]
lemma short : W₀ g l 0.16 < i₀ g l*j₀ g l*supportU g l := by
  have he : u g-α g l-β g l<supportU g l := by unfold supportU;linarith only [c.pos]
  have hw := mul_lt_mul_of_pos_left he (mul_pos (i_pos c) (j_pos c))
  have hs : 0≤0.16*Large.gap g^2*u g := mul_nonneg
    (mul_nonneg (by norm_num) (sq_nonneg _)) (upos a.term.sel).le
  have ht := mul_pos (mul_pos (upos a.term.sel) c.pos) (h_pos a c)
  unfold W₀ Euler.rawW i₀ j₀ at *
  linarith only [hs,hw,ht]

include b
lemma A_nn : 0≤A₀ g l := by
  apply integral_nonneg_of_ae
  rw [EventuallyLE,ae_restrict_iff' (H_meas _ _ _)]
  filter_upwards [left_range a b c] with x hx h
  exact (hx h).1
lemma B_nn : 0≤B₀ g l := by
  apply integral_nonneg_of_ae
  rw [EventuallyLE,ae_restrict_iff' (H_meas _ _ _)]
  filter_upwards [right_range a b c] with x hx h
  exact (hx h).1

variable (hs:0.16*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hα:height g l+Large.gap g≤α g l)
include hs hα
lemma balance : K₀ g l*(i₀ g l*A₀ g l+j₀ g l*B₀ g l)-A₀ g l*B₀ g l≤K₀ g l*W₀ g l 0.16 := by
  linarith only [product a b c,mul_le_mul_of_nonneg_left (fund a b c hs hα) (K_pos a c).le]
lemma B_budget : j₀ g l*B₀ g l ≤ W₀ g l 0.16 := by
  have hw := (short a c).trans (mul_lt_mul_of_pos_left (U_lt a c) (mul_pos (i_pos c) (j_pos c)))
  have ha : A₀ g l < j₀ g l*K₀ g l := by
    apply lt_of_mul_lt_mul_left _ (i_pos c).le
    rw [← mul_assoc]
    exact (A_budget a b c hs hα).trans_lt hw
  have hb : B₀ g l < i₀ g l*K₀ g l := by
    by_contra! h
    linarith only [balance a b c hs hα,mul_lt_mul_of_pos_left hw (K_pos a c),
      mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr h)]
  apply le_of_mul_le_mul_left _ (K_pos a c)
  linarith only [balance a b c hs hα,mul_nonneg (A_nn a b c) (sub_nonneg.mpr hb.le)]

#print axioms B_budget


end Colouring.Continuum.Residual.Arms
