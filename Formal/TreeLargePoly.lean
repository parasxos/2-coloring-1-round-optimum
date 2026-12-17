module

public import TreeLargeArea

@[expose] public section


/-! A13. Cubic support inequalities. The exact Simpson identity for
a cubic proves the required monotonicity on closed intervals. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

def a₀ : ℝ := 0.035366/4
def A (N : ℝ) := a₀*(N+1)*(N^2+1)-(N-1)^2/12
def B (N : ℝ) := a₀*(N^2+2*N+3)-(N-1)/12
def C (N : ℝ) := a₀*(N+3)+1/6
def P (N D : ℝ) := A N+B N*D+C N*D^2+a₀*D^3
def deriv (N D : ℝ) :=
  a₀*(3*N^2+2*N+1+(2*N+2)*D+D^2)-(N-1)/6-D/12

lemma proj (h : N = 1+2*t+D) : F t D = P N D := by
  rw [h]
  unfold F P A B C a₀
  ring

lemma B_min (N : ℝ) : -0.0121 < B N := by
  unfold B a₀
  linarith only [sq_nonneg (0.035366/4*(N+1)-1/24)]

lemma C_min (h : 2.38 ≤ N) : 0.214 < C N := by
  unfold C a₀
  linarith only [h]

lemma deriv_neg (hn : 2.38 ≤ N) (hn' : N ≤ 3.8) (hd : 0 ≤ D) (hd' : D ≤ 0.813) :
    deriv N D ≤ 0 := by
  unfold deriv a₀
  linarith only [hn',hd',mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hn'),
    mul_nonneg hd (sub_nonneg.mpr hd'),mul_nonneg hd (sub_nonneg.mpr hn')]

lemma P_anti {M : ℝ} (hn : 2.38 ≤ N) (hm : N ≤ M) (hm' : M ≤ 3.8)
    (hd : 0 ≤ D) (hd' : D ≤ 0.813) : P M D ≤ P N D := by
  have h₁ := deriv_neg hn (hm.trans hm') hd hd'
  have h₂ := deriv_neg (N:=(N+M)/2) (by linarith) (by linarith) hd hd'
  have h₃ := deriv_neg (hn.trans hm) hm' hd hd'
  have ht := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hm)
    (show deriv N D+4*deriv ((N+M)/2) D+deriv M D ≤ 0 by linarith only [h₁,h₂,h₃])
  unfold deriv at ht
  unfold P A B C
  linarith only [ht]

lemma P_tangent {b : ℝ} (hn : 3.1 ≤ N) (hb : 3.1 ≤ b) (hd : 0 ≤ D) :
    P b D + (N-b)*deriv b D ≤ P N D := by
  have hp : 0 ≤ a₀*(N+2*b+1+D)-1/12 := by
    unfold a₀
    linarith only [hn,hb,hd]
  have hw := mul_nonneg (sq_nonneg (N-b)) hp
  unfold P A B C deriv
  linarith only [hw]

lemma inc {d μ : ℝ} (hl : 0 ≤ d) (hd : d ≤ D) (hc : μ ≤ C N)
    (he : 0 ≤ -0.0121 + 2*(C N-μ)*d+3*a₀*d^2) :
    P N d-μ*d^2 ≤ P N D-μ*D^2 := by
  have hh : 0 ≤ B N+2*(C N-μ)*d+3*a₀*d^2 := by linarith only [B_min N,he]
  have hp : 0 ≤ C N-μ+a₀*(D+2*d) :=
    add_nonneg (sub_nonneg.mpr hc) (mul_nonneg (by unfold a₀; norm_num)
      (by linarith only [hl,hd]))
  unfold P
  linarith only [mul_nonneg (sub_nonneg.mpr hd) hh,mul_nonneg (sq_nonneg (D-d)) hp]

lemma monotone_D {d : ℝ} (hn : 2.38 ≤ N) (hl : 0.19 ≤ d) (hd : d ≤ D) :
    P N d ≤ P N D := by
  have hc := C_min hn
  have hh : 0 ≤ -0.0121 + 2*(C N-0)*d+3*a₀*d^2 := by
    have hu := mul_le_mul hc.le hl (by norm_num) (by linarith only [hc])
    unfold a₀
    linarith only [hu,sq_nonneg d]
  simpa only [zero_mul,sub_zero] using inc (by linarith only [hl] : 0 ≤ d) hd
    (by linarith only [hc] : 0 ≤ C N) hh

#print axioms P_anti
#print axioms monotone_D
end Colouring.Continuum.Large.Scalar
