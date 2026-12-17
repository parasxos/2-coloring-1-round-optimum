module

public import StrictMatchingShell

@[expose] public section


/-! A13. All lengths here are measured in units of the remaining
gap u. The area E is measured in units of u². -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

def G (N : ℝ) := (N-1)^2/4-0.035366*N^3
def S (D E e : ℝ) := e*(D-e-E)
abbrev lstar := Matching.L
def charge (D : ℝ) := lstar D+(lstar D)^2/2
def GD (D : ℝ) := max 0.0197 (D^2/4)
def F (t D : ℝ) :=
  0.035366*(1+t+D)*((1+t+D)^2+t^2)-t*(t/3+D/2)
def Integrated (t D E e L : ℝ) :=
  t*F t D < L*e*(D/2-e/3)+(t-L)*GD D-E*(t^2/2-charge D+L*e/2)

structure Inputs (N D t E e : ℝ) : Prop where
  length : N = 1+2*t+D
  lo : 2.38 < N
  hi : N < 3.94
  gap : 0.08*N < D
  ratio : D < 0.813
  left : 0.251*N < t
  term : N/3 ≤ t+e
  score : 0.035366*N^3 < (t+e)*(t+D-e-E)
  area : 0 ≤ E
  width : 0 < e
  effective : e < D-E

namespace Inputs
variable (a : Inputs N D t E e)
include a

lemma dlow : 0.19 < D := by linarith only [a.lo,a.gap]
lemma dhigh : D < 0.498*N-1 := by linarith only [a.left,a.length]
lemma tlow : 0.504*(1+D) < t := by linarith only [a.left,a.length,a.lo]
lemma positive : 0 < t := by linarith only [a.left,a.lo]
lemma tgap : 0.1 < t-D := by linarith only [a.tlow,a.ratio]
lemma gain : 0 < S D E e := mul_pos a.width (by linarith only [a.effective])

lemma square : (e-D/2)^2+(t+e)*E < G N := by
  have he : (N-1)^2/4=(t+D/2)^2 := by rw [a.length]; ring
  unfold G
  linarith only [a.score,he]

lemma s_lower : D^2/4-G N+t*E < S D E e := by
  unfold S
  linarith only [a.square]

lemma ne : N*E < 3*G N := by
  linarith only [a.square,sq_nonneg (e-D/2),mul_le_mul_of_nonneg_right a.term a.area]

lemma red : (e-D/2)^2 < G N := by
  linarith only [a.square,mul_nonneg (add_pos a.positive a.width).le a.area]

lemma lstar_lt : 0 < lstar D ∧ lstar D < 0.20245 := by
  have hp := a.dlow
  have hu : 0 < 2+4*D := by linarith only [hp]
  exact ⟨div_pos (by linarith only [hp]) hu,(div_lt_iff₀ hu).mpr (by linarith only [a.ratio])⟩

lemma charge_lt : charge D < 0.223 := by
  obtain ⟨hl,hu⟩ := a.lstar_lt
  unfold charge
  linarith only [hu,mul_pos (sub_pos.mpr hu) (add_pos (by norm_num : (0:ℝ)<0.20245) hl)]

lemma retained : 0 < t^2/2-charge D := by
  have hp := a.dlow
  have hd : 0 < 2+4*D := by linarith only [hp]
  have hw : lstar D < 0.16+0.14*(D-0.19) := by
    apply (div_lt_iff₀ hd).mpr
    linarith only [hp,sq_nonneg (D-0.19)]
  obtain ⟨hl,hu⟩ := a.lstar_lt
  unfold charge
  have h₀ : 0 < 0.504*(1+D) := by linarith only [hp]
  linarith only [hw,hp,mul_pos (sub_pos.mpr hu) hl,sq_nonneg (D-0.19),
    mul_pos (sub_pos.mpr a.tlow) (add_pos a.positive h₀)]

#print axioms retained
end Inputs
end Colouring.Continuum.Large.Scalar
