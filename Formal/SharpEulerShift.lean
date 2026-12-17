module

public import SharpEulerFinal
public import TreeEulerPrice

@[expose] public section


/-! R10. A displacement from equal spacing costs at most
9 (1-z) z² / 64 at the actual Euler price. -/
namespace Colouring.Continuum.Residual
namespace Cubic.Inputs
variable {N z h e κ:ℝ} {n:ℕ} (a : Inputs N z e κ h n)
include a
open Euler

lemma move_cap :
    ((N-1-z)/2-h)*(e-3*z/4) ≤ 9*z^2/32 := by
  rw [←a.depth]
  linarith only [mul_le_mul_of_nonneg_right a.upper a.ep.le,sq_nonneg (4*e-3*z)]

lemma shift_slope (hh:h ≤ 1/8) :
    (h+(1+z)/2)*z/2 ≤ (1-z)*((N-1-z)/2-h)/2 := by
  have hn : (3:ℝ) ≤ n := by exact_mod_cast a.nmin
  have hl : 1.8*z ≤ (N-1-z)/2-h := by
    linarith only [a.depth,mul_le_mul_of_nonneg_right hn a.ep.le,a.e_floor]
  have hw : h+(1+z)/2 ≤ 1 := by linarith only [hh,a.zcap]
  linarith only [mul_le_mul_of_nonneg_right hw a.zp.le,
    mul_le_mul (show 2/3 ≤ 1-z by linarith only [a.zcap]) hl
      (by linarith only [a.zp]) (by linarith only [a.zcap]),a.zp]

lemma tangent (hh:h ≤ 1/8) :
    -(9*(1-z)*z^2/64) ≤
      ((h+(1+z)/2)*z/2-(1-z)*((N-1-z)/2-h)/2)*(e-3*z/4) := by
  rcases le_total e (3*z/4) with hw|hw
  · have hs : 0 ≤ 1-z := by linarith only [a.zcap]
    exact (neg_nonpos.mpr (by positivity)).trans
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (a.shift_slope hh)) (sub_nonpos.mpr hw))
  have hs : 0 ≤ h+(1+z)/2 := by linarith only [a.zp,a.hp]
  linarith only [mul_le_mul_of_nonneg_left a.move_cap (show 0≤1-z by linarith only [a.zcap]),
    mul_nonneg (mul_nonneg hs a.zp.le) (sub_nonneg.mpr hw)]

set_option maxHeartbeats 600000 in
lemma shift_lower (β:ℝ) (hh:h ≤ 1/8)
    (hq:(3.90-N)*z*(1+z)/16 ≤4*(Q N z e-Q₀)) :
    (h+z)*β*(1+h-β+2*z)+δ z h (β-h-z) ≤ exactPrice N z h e := by
  have hp : 0 ≤ 4*N-2*h-z-1 := by linarith only [a.lo,hh,a.zcap]
  unfold δ exactPrice
  dsimp only
  linarith only [hq,a.tangent hh,mul_nonneg hp (sq_nonneg (e-3*z/4)),
    sq_nonneg z,mul_nonneg (sq_nonneg z) a.zp.le]

lemma raw_displacement {u:ℝ} (β:ℝ) (hu:0<u) (hh:h ≤ 1/8)
    (hq:(3.90-N)*z*(1+z)/16 ≤4*(Q N z e-Q₀)) :
    (u*h+u*z)*β*(u+u*h-β+2*(u*z))+rawδ u (u*z) (u*h) β ≤ u^3*exactPrice N z h e := by
  rw [rawδ,mul_div_cancel_left₀ z hu.ne',mul_div_cancel_left₀ h hu.ne',
    show (β-u*h-u*z)/u=β/u-h-z by field_simp]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (a.shift_lower (β/u) hh hq) (pow_nonneg hu.le 3))
  apply le_of_eq
  field_simp

#print axioms raw_displacement
end Cubic.Inputs
end Colouring.Continuum.Residual
