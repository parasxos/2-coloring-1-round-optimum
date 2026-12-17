module

public import TreeLargeMany

@[expose] public section


/-! A13. The full-row obstruction uses the smaller factor β in the
final estimate, so only S > h(D-h) is needed. -/

noncomputable section
namespace Colouring.Continuum.Large.Scalar

variable {N D t E e L h : ℝ}

lemma large_column {i j : ℝ} (hi : 0 ≤ i) (hi' : i ≤ 1) (hj : 0 ≤ j)
    (hh : D < 2*h) (hp : 1/16 < h*D) :
    -h^2+i*h*D+i*j*(1+D-2*h-i-j) ≤ h*(D-h) := by
  have hh₁ : i*(1-i) ≤ 1/4 := by linarith only [sq_nonneg (i-1/2)]
  have hh₂ : i*(1-i) ≤ 4*h*D := by linarith only [hp,hh₁]
  linarith only [mul_le_mul_of_nonneg_right hh₂ (sub_nonneg.mpr hi'),
    mul_nonneg hi (sq_nonneg (1-i-2*j)),mul_nonneg (mul_nonneg hi hj) (sub_nonneg.mpr hh.le)]

lemma full_row {β p : ℝ} (hk : 0 < 1-D) (hk' : 1-D ≤ p) (hp : p < 1)
    (hb : 0 < β) (hb' : β < h) (he : h-E/(1-D) ≤ β) (ha : E < (1-D)^2)
    (hw : 0 < (1-p)*(D-β)-p*h) : β*((1-p)*(D-β)-p*h) ≤ h*(D-h) := by
  have hd : β < D := by
    by_contra! h'
    have h₀ := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp.le) (sub_nonpos.mpr h')
    linarith only [hw,h₀,mul_pos (hk.trans_le hk') (hb.trans hb')]
  have h₁ : h-β ≤ E/(1-D) := by linarith only [he]
  have h₂ : h-β < 1-D := h₁.trans_lt ((div_lt_iff₀ hk).mpr (by linarith only [ha]))
  have h₃ : (1-p)*(D-β)-p*h ≤ D-h := by
    linarith only [mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hd.le),
      mul_le_mul_of_nonneg_right hk' (hb.trans hb').le,
      mul_lt_mul_of_pos_left h₂ (hb.trans hd)]
  exact mul_le_mul hb'.le h₃ hw.le (hb.trans hb').le

namespace Actual
variable (a : Actual N D t E e L)
include a

theorem short_columns {β p : ℝ} (hp : 0 ≤ p) (hp' : p < 1)
    (hs : t-L ≤ β → S D E e ≤
      -(t-L)^2+(1-p)*(t-L)*D+(1-p)*(β-(t-L))*(1+D-2*(t-L)-(1-p)-(β-(t-L)))) :
    β < t-L := by
  by_contra! hb
  exact a.gain_rows.2.not_ge ((hs hb).trans (large_column (sub_nonneg.mpr hp'.le)
    (sub_le_self 1 hp) (sub_nonneg.mpr hb) a.gain_rows.1 a.product))

theorem no_full {β p : ℝ} (hp : 1-D ≤ p) (hp' : p < 1)
    (hb : 0 ≤ β) (hb' : β < t-L) (he : t-L-E/(1-D) ≤ β)
    (hs : S D E e ≤ β*((1-p)*(D-β)-p*(t-L))) : False := by
  have hv := a.gain.trans_le hs
  have hw := pos_of_mul_pos_right hv hb
  exact a.gain_rows.2.not_ge (hs.trans (full_row (by linarith only [a.ratio]) hp hp'
    (pos_of_mul_pos_left hv hw.le) hb' he (guard_area a.toInputs).2 hw))

#print axioms short_columns
#print axioms no_full
end Actual
end Colouring.Continuum.Large.Scalar
