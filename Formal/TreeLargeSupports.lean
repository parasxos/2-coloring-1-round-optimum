module

public import TreeLargeWindow

@[expose] public section


/-! A13. Seven rational support regions for the remaining height.
The first two use a quadratic with negative discriminant. The others
use a lower endpoint in D and an endpoint or tangent in N. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

private lemma qlower {n v μ : ℝ} (hd : 0 ≤ D) (hv : 0 ≤ v) (hc : μ < C n)
    (hs : (B n+3*a₀*v^2)^2 ≤ 4*(C n-μ)*(A n-2*a₀*v^3)) : μ*D^2 ≤ P n D := by
  have hh : 0 ≤ a₀*(D-v)^2*(D+2*v) := by unfold a₀; positivity
  have ht := sq_nonneg (2*(C n-μ)*D+B n+3*a₀*v^2)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hc)
  unfold P
  linarith only [hs,ht,mul_nonneg (sub_pos.mpr hc).le hh]

private lemma endpoint {n μ d : ℝ} (hn : n ≤ N) (hd : 0 ≤ d) (hd' : d ≤ D)
    (hc : μ ≤ C n) (he : 0 ≤ -0.0121+2*(C n-μ)*d+3*a₀*d^2) :
    P N d-μ*d^2 ≤ P N D-μ*D^2 := by
  have hm : C n ≤ C N := by unfold C a₀; linarith only [hn]
  apply inc hd hd' (hc.trans hm)
  linarith only [he,mul_le_mul_of_nonneg_right hm hd]

namespace Inputs
variable (a : Inputs N D t E e)
include a

private lemma first_rows {n v r : ℝ} (hn : N ≤ n) (hu : n ≤ 3.8) (hv : 0 ≤ v)
    (hc : (3+r)/16 < C n)
    (hs : (B n+3*a₀*v^2)^2 ≤ 4*(C n-(3+r)/16)*(A n-2*a₀*v^3)) :
    Support t D r := by
  have hp : 0 ≤ D := by linarith only [a.dlow]
  have hw := (qlower hp hv hc hs).trans (P_anti a.lo.le hn hu hp a.ratio.le)
  rw [Support,proj a.length]
  linarith only [hw]

lemma row₁ (hn : N ≤ 3.64) : Support t D 0.50 := by
  apply a.first_rows (v:=0.45) hn (by norm_num) (by norm_num) <;> norm_num [A,B,C,a₀]

lemma row₂ (hn : N ≤ 3.8) : Support t D 0.36 := by
  apply a.first_rows (v:=0.30) hn (by norm_num) (by norm_num) <;> norm_num [A,B,C,a₀]

private lemma by_tangent {n n' d b r : ℝ} (hn : n ≤ N) (hn' : N ≤ n') (hd : d ≤ D)
    (hl : 3.1 ≤ n) (hb : 3.1 ≤ b) (h₀ : 0 ≤ d)
    (hc : (3+r)/16 ≤ C n) (he : 0 ≤ -0.0121+2*(C n-(3+r)/16)*d+3*a₀*d^2)
    (lo : (3+r)/16*d^2 ≤ P b d + (n-b)*deriv b d)
    (hi : (3+r)/16*d^2 ≤ P b d + (n'-b)*deriv b d) : Support t D r := by
  have hx : (3+r)/16*d^2 ≤ P b d + (N-b)*deriv b d := by
    rcases le_total 0 (deriv b d) with h|h
    · linarith only [lo,mul_le_mul_of_nonneg_right hn h]
    linarith only [hi,mul_le_mul_of_nonpos_right hn' h]
  have hv := hx.trans (P_tangent (hl.trans hn) hb h₀)
  rw [Support,proj a.length]
  linarith only [hv,endpoint hn h₀ hd hc he]

lemma row₃ (hn : 3.8 ≤ N) : Support t D 0.30 := by
  have hd : 0.304 ≤ D := by linarith only [hn,a.gap]
  apply a.by_tangent (b:=3.9) hn a.hi.le hd <;> norm_num [A,B,C,a₀,P,deriv]

lemma row₄ (hn : 3.8 ≤ N) (hd : 0.40 ≤ D) : Support t D 0.36 := by
  apply a.by_tangent (b:=3.9) hn a.hi.le hd <;> norm_num [A,B,C,a₀,P,deriv]

private lemma by_upper {n n' d r : ℝ} (hn : n ≤ N) (hn' : N ≤ n') (hd : d ≤ D)
    (hu : n' ≤ 3.8) (h₀ : 0 ≤ d)
    (hc : (3+r)/16 ≤ C n) (he : 0 ≤ -0.0121+2*(C n-(3+r)/16)*d+3*a₀*d^2)
    (hi : (3+r)/16*d^2 ≤ P n' d) : Support t D r := by
  have hv := hi.trans (P_anti a.lo.le hn' hu h₀ (hd.trans a.ratio.le))
  rw [Support,proj a.length]
  linarith only [hv,endpoint hn h₀ hd hc he]

lemma row₅ (hn : 3.64 ≤ N) (hn' : N ≤ 3.70) (hd : 0.60 ≤ D) : Support t D 0.50 := by
  apply a.by_upper hn hn' hd <;> norm_num [A,B,C,a₀,P]

lemma row₆ (hn : 3.70 ≤ N) (hn' : N ≤ 3.76) (hd : 0.66 ≤ D) : Support t D 0.50 := by
  apply a.by_upper hn hn' hd <;> norm_num [A,B,C,a₀,P]

lemma row₇ (hn : 3.76 ≤ N) (hd : 0.70 ≤ D) : Support t D 0.50 := by
  apply a.by_tangent (b:=3.83) hn a.hi.le hd <;> norm_num [A,B,C,a₀,P,deriv]

#print axioms row₁
#print axioms row₇
end Inputs
end Colouring.Continuum.Large.Scalar
