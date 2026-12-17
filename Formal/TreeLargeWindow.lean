module

public import TreeLargePoly

@[expose] public section


/-! A13. The integrated inequality localizes the normalized size and
excludes the constant branch of the shell maximum. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

structure Actual (N D t E e L : ℝ) : Prop extends Inputs N D t E e where
  positiveL : 0 < L
  short : L < t
  count : L = e ∨ (2*e ≤ L ∧ D-E ≤ 2*e)
  compare : Integrated t D E e L

lemma strip_value (D e : ℝ) : e*(D/2-e/3) ≤ 3*D^2/16 := by
  linarith only [sq_nonneg (4*e-3*D)]

private lemma early (hd : 0.19 < D) (hu : D < 0.554) : GD D < P 3.12 D := by
  have hp : 0.016-0.009*D+0.22*D^2 < P 3.12 D := by
    unfold P A B C a₀
    linarith only [hd,sq_nonneg D,pow_pos (by linarith only [hd] : 0 < D) 3]
  apply lt_of_le_of_lt _ hp
  unfold GD
  apply max_le
  · linarith only [hd,sq_nonneg (D-0.19)]
  linarith only [hu,mul_pos (sub_pos.mpr hd) (sub_pos.mpr hu)]

private lemma diagonal (hl : 3.12 < N) (hu : N < 3.52) : 0.0197 < P N (0.08*N) := by
  unfold P A B C a₀
  linarith only [hu,sq_nonneg (N-3.52),
    mul_nonneg (sub_nonneg.mpr hl.le) (sq_nonneg (N-3.52))]

def Support (t D r : ℝ) := (3+r)*D^2/16 ≤ F t D

namespace Actual
variable (a : Actual N D t E e L)
include a

lemma competition : t*F t D < L*(3*D^2/16)+(t-L)*GD D-E*(t^2/2-charge D) := by
  have h₁ := mul_le_mul_of_nonneg_left (strip_value D e) a.positiveL.le
  have h₂ := mul_nonneg a.area (mul_nonneg a.positiveL.le a.width.le)
  have he := a.compare
  unfold Integrated at he
  linarith only [he,h₁,h₂]

lemma below : P N D < GD D := by
  rw [← proj a.length]
  have hw : 3*D^2/16 ≤ GD D :=
    (show 3*D^2/16 ≤ D^2/4 from by linarith only [sq_nonneg D]).trans (le_max_right _ _)
  apply lt_of_mul_lt_mul_left _ a.positive.le
  linarith only [a.competition,mul_nonneg a.area a.retained.le,
    mul_le_mul_of_nonneg_left hw a.positiveL.le]

lemma size : 3.12 < N := by
  by_contra! h
  have hu : D < 0.554 := by linarith only [a.dhigh,h]
  exact (early a.dlow hu).not_ge ((P_anti a.lo.le h (by norm_num)
    (by linarith only [a.dlow] : 0 ≤ D) a.ratio.le).trans a.below.le)

lemma start : 0.78 < t := by linarith only [a.size,a.left]

lemma gd : GD D = D^2/4 := by
  unfold GD
  apply max_eq_right
  by_contra! h
  have hd : D < 0.281 := by linarith only [h,sq_nonneg (D-0.281)]
  have he := diagonal a.size (by linarith only [hd,a.gap])
  have hj := monotone_D a.lo.le (show 0.19 ≤ 0.08*N by linarith only [a.lo]) a.gap.le
  have hw := a.below
  rw [GD,max_eq_left h.le] at hw
  exact he.not_ge (hj.trans hw.le)

lemma height {r : ℝ} (hr : Support t D r) :
    r*t*D^2+16*(t^2/2-charge D)*E < (t-L)*D^2 := by
  have hx := a.competition
  rw [a.gd] at hx
  unfold Support at hr
  linarith only [hx,mul_le_mul_of_nonneg_left hr a.positive.le]

lemma floor {r : ℝ} (hr : Support t D r) : r*t < t-L := by
  have hp : 0 < D := by linarith only [a.dlow]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  linarith only [a.height hr,mul_nonneg a.retained.le a.area]

#print axioms height
end Actual
end Colouring.Continuum.Large.Scalar
