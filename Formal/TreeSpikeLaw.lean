module

public import TreeSpikeAverage

@[expose] public section


/-! A06. The same row cost occurs twice in the low square and once
against each initial rank. Its exact cancellation removes the additive
error from the diagonal part of the discriminant. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau
open Collapse (Bounded)
variable {f : Rule} {s m l : I} {g : I → ℝ}

set_option maxHeartbeats 600000 in
theorem spike_discriminant (a : FlatLow f s) (hi : Initial f s)
    (hm : highMixed f s m) (hs : s ≤ σ m)
    (hg : Law (Iio (lowerCut (flipOuter f))) g)
    {C : ℝ} (hβ : ∀ᵐ x, x<lowerCut (flipOuter f) → rowCost (flipOuter f) x ≤ 0 * V (flipOuter f) x)
    (he : Tree.quadratic 1 (event f) (endWeight s) = (s:ℝ)^2 * (-C))
    (hl : Law (Iio l) g)
    (hb : ∀ᵐ p : P, p.1 < l → p.2 < l →
      1-(upperTrace (flipOuter f) p.1:ℝ)*(upperTrace f p.2:ℝ)+rowCost f p.1 ≤ F₂ f p.1 p.2) :
    let v := avg g (V f)
    let r := avg g (V (flipOuter f))
    let w := t f+bCut f
    let z := q f-bCut f
    max (z*v+w*r-avg g (rowCost f)-w*(upperCut f-q f)) 0 ^ 2 ≤ 4*C*(r*v) := by
  obtain ⟨i,h,hi',hh,hw⟩ := endpoint_laws hi.pos hs
  have he' := endpoint_scale a.meas hi' hh hw
  have hc : Tree.quadratic 1 (event f) (i+h) = -C :=
    mul_left_cancel₀ (pow_ne_zero 2 (show (s:ℝ) ≠ 0 from (show (0:ℝ)<s from hi.pos).ne'))
      (he'.symm.trans he)
  have hw' : Bounded (i+h) := hi'.bd.add hh.bd
  have hd : Bounded (g-i) := hg.bd.sub hi'.bd
  have hC : 0 ≤ C := neg_nonpos.mp (hc.symm.trans_le
    (hi.sel.best.quadratic_nonpos (event_meas a.meas) (dir hw')))
  have heq : 2*Tree.quadratic 1 (event f) (g-i) = pair f (g-i) (g-i) :=
    kernel_quad a.meas (dir hd)
  have hep : 2*Tree.polar 1 (event f) (g-i) (i+h) = pair f (g-i) (i+h) :=
    kernel_polar a.meas (dir hd) (dir hw')
  rw [pair_sub_left a.meas hg.bd hi'.bd hd,pair_sub_right a.meas hg.bd hg.bd hi'.bd,
    pair_sub_right a.meas hi'.bd hg.bd hi'.bd,pair_symm f i g] at heq
  rw [pair_sub_left a.meas hg.bd hi'.bd hw',pair_add_right a.meas hg.bd hi'.bd hh.bd,
    pair_add_right a.meas hi'.bd hi'.bd hh.bd] at hep
  have h₁ := spike_self a hl hb
  have h₂ := low_self a hi.sel.orient (hi'.enlarge (Iio_subset_Iio hi.low))
  have h₃ := spike_initial a hi hg hi' hβ
  have h₄ := high_difference hi hm hg hi' hh
  rw [(avg_initial_zero hi hi').1,(avg_initial_zero hi hi').2] at h₂
  let v := avg g (V f)
  let r := avg g (V (flipOuter f))
  let w := t f+bCut f
  let z := q f-bCut f
  let B := z*v+w*r-avg g (rowCost f)-w*(upperCut f-q f)
  have he₁ : -Tree.quadratic 1 (event f) (g-i) ≤ r*v := by
    unfold v r
    linarith only [heq,h₁,h₂,h₃]
  have he₂ : B ≤ -2*Tree.polar 1 (event f) (g-i) (i+h) := by
    unfold B z w v r
    linarith only [hep,h₂,h₃,h₄]
  have hd' := hi.sel.best.discriminant (event_meas a.meas) (dir hd) (dir hw')
  rw [hc] at hd'
  have hu : max B 0 ≤ |-2*Tree.polar 1 (event f) (g-i) (i+h)| :=
    max_le (he₂.trans (le_abs_self _)) (abs_nonneg _)
  have hu' := pow_le_pow_left₀ (le_max_right _ _) hu 2
  rw [sq_abs] at hu'
  change max B 0 ^ 2 ≤ 4*C*(r*v)
  linarith only [hu',hd',mul_le_mul_of_nonneg_left he₁ hC]

lemma avg_row_bound (ha : Alternating f) (hg : Law (Iio (lowerCut (flipOuter f))) g)
    (h : ∀ᵐ x, x<lowerCut (flipOuter f) → rowCost f x ≤ 0.022 * V f x) :
    avg g (rowCost f) ≤ 0.022 * avg g (V f) := by
  rw [← avg_smul]
  refine integral_mono_ae (law_weighted_int hg.bd (rowCost_bd ha).int)
    (law_weighted_int hg.bd ((V_bd ha).int.const_mul _)) ?_
  filter_upwards [h] with x hx
  by_cases he : x < lowerCut (flipOuter f)
  · exact mul_le_mul_of_nonneg_left (hx he) (hg.pos _)
  rw [hg.supp x he,zero_mul,zero_mul]

#print axioms spike_discriminant
end Colouring.Continuum.Hessian
