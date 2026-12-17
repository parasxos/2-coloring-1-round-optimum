module

public import TreeLargeFirst

@[expose] public section


/-! A13. At every later prefix the width of the previous pair and
the area credit force separation from a full-row configuration. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

namespace Actual
variable (a : Actual N D t E e L)
include a

private lemma distance {r w c : ℝ} (hl : 2*e ≤ L) (hs : Support t D r)
    (hw : w ≤ t^2/2-charge D) (hc : 0 ≤ c) (h₀ : 0.813^2*c ≤ 24*w) :
    (3*r-1)/2*t+c*E < t-L-e := by
  have hh : c*D^2 ≤ 24*(t^2/2-charge D) := by
    linarith only [mul_le_mul_of_nonneg_right a.square_cap.le hc,hw,h₀]
  apply lt_of_mul_lt_mul_right _ (sq_nonneg D)
  linarith only [a.height hs,mul_le_mul_of_nonneg_right hh a.area,
    mul_le_mul_of_nonneg_right hl (sq_nonneg D)]

private lemma apart (hl : 2*e ≤ L) (hn : 3.8 ≤ N → 0.40 ≤ D) :
    E/2 < t-L-e ∧ t*E < (t-L-e)^2 := by
  have ht := a.positive
  have he := a.area
  rcases le_total N 3.64 with h|h
  · have hw : 0.08 ≤ t^2/2-charge D := by
      linarith only [a.start,a.charge_lt,sq_nonneg (t-0.78)]
    have hh := a.distance hl (a.row₁ h) hw (c:=2) (by norm_num) (by norm_num)
    have h₀ : 0.25*t+2*E < t-L-e := by linarith only [hh]
    have h₁ := pow_lt_pow_left₀ h₀ (by positivity) (show (2:ℕ) ≠ 0 by norm_num)
    constructor <;> linarith only [h₀,h₁,sq_nonneg (0.25*t-2*E),mul_nonneg ht.le he,he,ht]
  have hw : 0.19 ≤ t^2/2-charge D := by
    linarith only [a.high_t h,a.charge_lt,sq_nonneg (t-0.91)]
  have hh := a.distance hl (a.regular hn) hw (c:=6.8) (by norm_num) (by norm_num)
  have h₀ : 0.04*t+6.8*E < t-L-e := by linarith only [hh]
  have h₁ := pow_lt_pow_left₀ h₀ (by positivity) (show (2:ℕ) ≠ 0 by norm_num)
  constructor <;> linarith only [h₀,h₁,sq_nonneg (0.04*t-6.8*E),mul_nonneg ht.le he,he,ht]

lemma gain_rows : D < 2*(t-L) ∧ (t-L)*(D-(t-L)) < S D E e := by
  rcases a.count with he|⟨hl,hd⟩
  · exact a.first_gain he
  by_cases hn : 3.8 ≤ N → 0.40 ≤ D
  · obtain ⟨he,hq⟩ := a.apart hl hn
    have hh : 0 < t-L-e := by linarith only [a.area,he]
    unfold S
    constructor <;> linarith only [hd,he,hq,mul_nonneg a.positiveL.le a.area,
      mul_le_mul_of_nonneg_right hd hh.le]
  push Not at hn
  exact a.exceptional_gain hn.1 hn.2.le

#print axioms gain_rows
end Actual
end Colouring.Continuum.Large.Scalar
