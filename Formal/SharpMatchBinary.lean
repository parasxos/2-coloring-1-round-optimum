module

public import SharpMatchOrientation
public import StrictMatchingScale

@[expose] public section


/-! K02. The homogeneous binary polynomial, including the exact
factorization at the tree root. The credit inequality is enough here.
The argument leaves any unused credit on the favorable side. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Match
open Colouring.Matching

def binary (k a r:ℝ) :=
  k*r*(a^2-r^2)-r^2*(a-r)^2+(a-r)^3*(k-(a-r)+(2*(a-r)-k)/3)

def base (k K:ℝ) := 3*k^4/8+K*((k-K)^3-K^3)/24

def charge (K H Q:ℝ) :=
  (1+H)^3/3+Q-binary 1 (1+H) (H+(1-K)/2)-Q*K^4

def floor (K D H z N Q A i:ℝ) :=
  base (1-z) K + Q*K^4+P₀ K D H z N (charge K H Q)+(H+z/2)*i*A

variable {N z h e κ H i j A B K D Q:ℝ}

theorem base_eq (k K:ℝ) : binary k k ((k-K)/2)=base k K := by
  unfold base binary
  ring

lemma square (K H:ℝ) :
    let m:=K*(1-K)/2
    charge K H (8*Tree.gammaT) =
      (1-K^2)*(K-Tree.r)^2*(3-2*Tree.r*K-K^2)/48+
      (H-m)^2*((1-K)^2/4+(H+2*m)/3) := by
  dsimp only
  rw [gamma_eq]
  unfold charge binary
  linear_combination (K-K^3)/24 * Tree.r_eq

lemma charge_lower (hp:0<K) (hu:K≤1) (hh:0≤H) (hq:8*Tree.gammaT≤Q) :
    (1-K^2)*(K-Tree.r)^2*(3-2*Tree.r*K-K^2)/48 ≤ charge K H Q := by
  refine le_trans (b:=charge K H (8*Tree.gammaT)) ?_ ?_
  · rw [square]
    apply le_add_of_nonneg_right
    have := sub_nonneg.mpr hu
    positivity
  have he:=pow_le_pow_left₀ hp.le hu 4
  rw [one_pow] at he
  unfold charge
  linarith only [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr he)]

set_option maxHeartbeats 1500000 in
lemma deletion_identity (N z h e κ i j Q A:ℝ) :
    (3+κ)/8*(1-z)^4+Q-revenue N z h e κ i j =
      floor (1-i-j) (j+z-i) (h+z/2) z N Q A i+
      (h+z)*(i*j*(1-2*(h+z/2)-i-j)-h*(h+z)-e*(z-e)-i*A)+
      (N-1-z-2*h)*(4*e-3*z)^2/96 := by
  unfold floor charge binary Colouring.Matching.P₀ base revenue
  dsimp only
  ring

theorem floor_le (a:Given N z h e κ H i j A B) (Q:ℝ) :
    floor (1-i-j) (j+z-i) H z N Q A i ≤
      (3+κ)/8*(1-z)^4+Q-revenue N z h e κ i j := by
  rw [deletion_identity N z h e κ i j Q A,←a.midpoint]
  exact (le_add_of_nonneg_right (mul_nonneg a.cp.le (sub_nonneg.mpr a.shellA))).trans
    (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith only [a.span]) (sq_nonneg _))
      (by norm_num)))

#print axioms floor_le
#print axioms charge_lower
end Colouring.Continuum.Residual.Localize.Match
