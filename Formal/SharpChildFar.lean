module

public import SharpChildTest

@[expose] public section


/-! W10. The extra linear charge depends on the smaller projection.
Keeping its denominator gives uniform price coefficients on two ranges. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z c f j A B P Q:ℝ}
namespace Side
variable (d:Side z c f j A B P Q)
include d

lemma mild (hd:0.1<j-f) (hj:j≤0.39) :
    P+lambda z j f ≤ 0.594 ∧ Q ≤ 0.594 := by
  constructor
  · have hf : f<0.29 := by linarith only [hd,hj]
    have hk : 0.152≤kw z j := by linarith only [hj,d.lower']
    have hv : lambda z j f ≤ f*(0.39-f)/(f+0.152) :=
      div_le_div₀ (mul_nonneg d.fp.le (by linarith only [hf]))
        (mul_le_mul_of_nonneg_left (sub_le_sub hj le_rfl) d.fp.le)
        (by linarith only [d.fp]) (by linarith only [hk])
    refine (add_le_add d.pc hv).trans ?_
    have h₀ : f+c ≤ f+0.161 := by linarith only [d.cap]
    refine le_trans (add_le_add_left (add_le_add_left h₀ _) _) ?_
    have hp := d.fp
    field_simp
    linarith only [mul_nonneg (sub_nonneg.mpr d.fmin.le) (sub_nonneg.mpr hf.le),hf,d.fmin]
  refine (d.large hd).trans ?_
  rw [←le_sub_iff_add_le',div_le_iff₀ d.jp]
  linarith only [mul_nonneg (sub_nonneg.mpr d.jmin.le) (sub_nonneg.mpr hj),
    mul_le_mul_of_nonneg_right d.cap.le d.jp.le,d.jmin,hj]

lemma steep (hd:0.1<j-f) (hj:0.39<j) :
    P+lambda z j f ≤ 0.617 ∧ Q ≤ 0.617 := by
  constructor
  · have hf : 0.16<f := by linarith only [hj,d.diff]
    have hm : 0.0879/(f+0.0879) ≤ kw z j/(f+kw z j) := by
      rw [div_le_div_iff₀ (by linarith only [d.fp]) (add_pos d.fp d.pos)]
      linarith only [mul_le_mul_of_nonneg_left d.lower.le d.fp.le]
    have he (v:ℝ) (hv:v≤j-f) :
        P+lambda z j f ≤ 0.56+0.022/f-0.0879/(f+0.0879)*v := by
      have ht := (mul_le_mul_of_nonneg_left hv (show 0≤(0.0879:ℝ)/(f+0.0879) from
        div_nonneg (by norm_num) (by linarith only [d.fp]))).trans
          (mul_le_mul_of_nonneg_right hm (by linarith only [hd]))
      have hi : lambda z j f = j-f-kw z j/(f+kw z j)*(j-f) := by
        have h₀ := add_pos d.fp d.pos
        unfold lambda
        generalize kw z j=k at h₀ ⊢
        field_simp
        ring
      linarith only [hi,ht,d.pc,d.jmax]
    have hp := d.fp
    rcases le_total f 0.29 with h|h
    · refine (he (0.39-f) (by linarith only [hj])).trans ?_
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr hf.le) (sub_nonneg.mpr h),hf,h]
    refine (he 0.1 hd.le).trans ?_
    field_simp
    linarith only [sq_nonneg (f-0.29),h]
  refine d.qmax.trans ?_
  rw [← le_sub_iff_add_le',div_le_iff₀ d.jp]
  linarith only [hj]

#print axioms mild
#print axioms steep
end Side
end Colouring.Continuum.Residual.Localize.Child
