module

public import TreeLargeHeight

@[expose] public section


/-! A13. The gain dominates the competing full-row value at the
first strip. The area term in the integrated estimate is retained. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

namespace Actual
variable (a : Actual N D t E e L)
include a

lemma square_cap : D^2 < 0.813^2 :=
  pow_lt_pow_left₀ a.ratio (by linarith only [a.dlow]) (by norm_num)

lemma credit (hs : Support t D 0.50) : (t/2)*E < (t-D)*(2*(t-L)-t) := by
  have hw : 0.104*t < t^2/2-charge D := by
    linarith only [a.charge_lt,a.start,sq_nonneg (t-0.78)]
  have hp : 0 < 2*(t-L)-t := by linarith only [a.floor hs]
  have h₁ := mul_le_mul_of_nonneg_right hw.le a.area
  have h₂ := mul_lt_mul_of_pos_right a.square_cap hp
  have h₃ := mul_lt_mul_of_pos_right a.tgap hp
  linarith only [a.height hs,h₁,h₂,h₃,hp]

private lemma first_support (he : L = e) (hs : Support t D 0.50) :
    D < 2*(t-L) ∧ (t-L)*(D-(t-L)) < S D E e := by
  have hw : e < t/2 := by linarith only [he,a.floor hs]
  have hp := a.credit hs
  rw [← he] at hw
  unfold S
  rw [← he]
  constructor <;> linarith only [hw,a.tgap,hp,mul_le_mul_of_nonneg_right hw.le a.area]

private lemma first_gap {x : ℝ} (he : L = e) (hx : 0 < x)
    (hg : G N < x^2) (ht : 2*x < t-D) :
    D < 2*(t-L) ∧ (t-L)*(D-(t-L)) < S D E e := by
  have hw : e-D/2 < x := by
    by_contra! h
    exact (a.red.trans hg).not_ge (pow_le_pow_left₀ hx.le h 2)
  have hh : x < t-L-D/2 := by linarith only [he,ht,hw]
  exact a.from_square (by linarith only [hh,hx])
    (hg.trans (pow_lt_pow_left₀ hh hx.le (by norm_num)))

lemma first_gain (he : L = e) :
    D < 2*(t-L) ∧ (t-L)*(D-(t-L)) < S D E e := by
  by_cases hs : Support t D 0.50
  · exact a.first_support he hs
  have hn : 3.64 ≤ N := (lt_of_not_ge (fun h => hs (a.row₁ h))).le
  rcases le_total N 3.70 with hu|hu
  · have hd : D < 0.60 := lt_of_not_ge (fun h => hs (a.row₅ hn hu h))
    exact a.first_gap he (x:=0.21) (by norm_num) ((G_le le_rfl hn).trans_lt (by norm_num [G]))
      (by linarith only [a.length,hn,hd])
  rcases le_total N 3.76 with hv|hv
  · have hd : D < 0.66 := lt_of_not_ge (fun h => hs (a.row₆ hu hv h))
    exact a.first_gap he (x:=0.18) (by norm_num)
      ((G_le (by norm_num) hu).trans_lt (by norm_num [G]))
      (by linarith only [a.length,hu,hd])
  have hd : D < 0.70 := lt_of_not_ge (fun h => hs (a.row₇ hv h))
  exact a.first_gap he (x:=0.165) (by norm_num)
    ((G_le (by norm_num) hv).trans_lt (by norm_num [G]))
    (by linarith only [a.length,hv,hd])

#print axioms first_gain
end Actual
end Colouring.Continuum.Large.Scalar
