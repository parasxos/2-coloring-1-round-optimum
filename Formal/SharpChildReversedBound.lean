module

public import SharpChildReverse

@[expose] public section


/-! W13. The small- and large-arm support planes exclude reversed
gaps outside the common displacement window. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {f j k W p v : ℝ}

structure Wrong (f j k W:ℝ) : Prop where
  kp : 0.0879<k
  klo : 0.932-2*f<k
  jp : 0.144<j
  fu : f<0.457
  gl : 0.07≤f-j
  gu : f-j<0.23
  nn : 0≤W
  first : W<0.04842*j-0.006988
  second : W<0.014968-0.03307*f

namespace Wrong
variable (d:Wrong f j k W)
include d
lemma left {t r:ℝ} (hj:j≤r) (hp:0<t) (ht:2*t*r≤0.04842)
    (hu:0.04842*r-0.006988<t*r^2) (he:t*(k+(f-j))<k*(f-j)) :
    (k+(f-j))*W < j^2*k*(f-j) := by
  have hh : W<t*j^2 := by
    linarith only [d.first,hu,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hj),
      mul_nonneg hp.le (sq_nonneg (r-j))]
  have hk : 0<k+(f-j) := by linarith only [d.kp,d.gl]
  linarith only [mul_lt_mul_of_pos_left hh hk,mul_le_mul_of_nonneg_left he.le (sq_nonneg j)]

lemma small (h:j≤0.18) :
    (k+(f-j))*W < j^2*k*(f-j) := by
  apply d.left h (by norm_num : (0:ℝ)<0.06) (by norm_num) (by norm_num)
  have he : 0.572-2*(f-j)<k := by linarith only [h,d.klo]
  linarith only [mul_pos (sub_pos.mpr he) (show 0<f-j-0.06 by linarith only [d.gl]),
    mul_nonneg (sub_nonneg.mpr d.gl) (sub_nonneg.mpr d.gu.le),d.gl,d.gu]

lemma right (hp:0<p) (h:p≤j) (hd:0.12≤f-j) (hu:p≤0.24)
    (hv:0<v) (hk:v≤k)
    (he : (v+(f-p))*(0.014968-0.03307*f)<p^2*v*(f-p)) :
    (k+(f-j))*W < j^2*k*(f-j) := by
  have hf : 0<f-p := by linarith only [hd,h]
  have hw : (v+(f-p))*W<p^2*v*(f-p) :=
    (mul_lt_mul_of_pos_left d.second (add_pos hv hf)).trans he
  have hi : W<p^2*(f-p) := by
    apply lt_of_mul_lt_mul_left _ hv.le
    linarith only [hw,mul_nonneg hf.le d.nn]
  have ht : (k+(f-p))*W<p^2*k*(f-p) := by
    linarith only [hw,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hi.le)]
  have hs : p^2*(f-p)≤j^2*(f-j) := by
    have hh : p^2≤(j+p)*(f-j) := by
      linarith only [mul_le_mul (show 2*p≤j+p by linarith only [h]) hd
        (by norm_num) (by linarith only [hp,h]),mul_le_mul_of_nonneg_right hu hp.le]
    linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh)]
  linarith only [ht,mul_le_mul_of_nonneg_right hs (hv.le.trans hk),mul_le_mul_of_nonneg_right h d.nn]

private lemma level (hp:0<p) (h:p≤j) (hd:0.12≤f-j) (hu:p≤0.24)
    {r:ℝ} (hr:r≤f) (hf:f≤0.42205)
    (h₁:(0.932-2*r+(r-p))*(0.014968-0.03307*r)<p^2*(0.932-2*r)*(r-p))
    (h₂:(0.0879+(0.42205-p))*(0.014968-0.03307*0.42205)<p^2*0.0879*(0.42205-p)) :
    (k+(f-j))*W < j^2*k*(f-j) := by
  apply d.right hp h hd hu (show 0<0.932-2*f by linarith only [hf]) d.klo.le
  rcases hr.eq_or_lt with he|he
  · rw [←he];exact h₁
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr (he.trans_le hf)).le
  linarith only [mul_le_mul_of_nonneg_left h₁.le (sub_nonneg.mpr hf),
    mul_lt_mul_of_pos_left h₂ (sub_pos.mpr he),mul_nonneg
      (show 0≤2*p^2+0.03307 by positivity) (mul_nonneg (sub_nonneg.mpr (he.trans_le hf).le)
        (mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hf)))]

theorem test (h:j≤0.18 ∨ 0.12≤f-j) :
    (k+(f-j))*W < j^2*k*(f-j) := by
  rcases le_or_gt j 0.18 with hj|hj
  · exact d.small hj
  have hd := h.resolve_left hj.not_ge
  rcases le_or_gt f 0.34 with hf|hf
  · apply d.left (show j≤0.22 by linarith only [hd,hf])
      (by norm_num : (0:ℝ)<0.081) (by norm_num) (by norm_num)
    have hk : 0.252≤k := by linarith only [d.klo,hf]
    linarith only [hk,hd,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hd)]
  rcases le_or_gt f 0.36 with hu|hu
  · rcases le_or_gt j 0.21 with hp|hp
    · apply d.left hp (by norm_num : (0:ℝ)<0.080) (by norm_num) (by norm_num)
      have hk : 0.212≤k := by linarith only [d.klo,hu]
      have hδ : 0.13≤f-j := by linarith only [hf,hp]
      linarith only [hk,hδ,mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hδ)]
    exact d.level (by norm_num) hp.le hd (by norm_num) hf.le
      (by linarith only [hu]) (by norm_num) (by norm_num)
  rcases le_or_gt f 0.42205 with hv|hv
  · exact d.level (by norm_num) hj.le hd (by norm_num) hu.le hv (by norm_num) (by norm_num)
  apply d.right (by norm_num) hj.le hd (by norm_num) (by norm_num) d.kp.le
  linarith only [hv,sq_nonneg (f-0.42205)]

#print axioms test
end Wrong
end Colouring.Continuum.Residual.Localize.Child
