module

public import SharpChildTest

@[expose] public section


/-! W10. The case of nearby shifted cuts works for either orientation. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z c f j A B P Q:ℝ}
namespace Side
variable (d:Side z c f j A B P Q)
include d

private lemma convex {x:ℝ} (hl:0.125≤x) (hu:x≤0.25) :
    x+c+0.022/x ≤ 0.499 := by
  rw [←le_sub_iff_add_le',div_le_iff₀ (show 0<x by linarith only [hl])]
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu),hl,hu,
    mul_le_mul_of_nonneg_right d.cap.le (show 0≤x by linarith only [hl])]

private lemma endpoint (hd:j-f≤0.1) :
    (0.932-2*j)*(j-0.1)^2 ≤ kw z j*f^2 :=
  mul_le_mul d.lower'.le (pow_le_pow_left₀ (by linarith only [d.jmin])
    (by linarith only [hd]) 2) (sq_nonneg _) d.pos.le

private lemma mid_caps {x y M:ℝ} (hx:x≤f) (hy:y≤j)
    (hp:0.022 ≤ (M-0.48)*x) (hq:0.011 ≤ (M-0.56)*y) (hm:0.56≤M) :
    P≤M ∧ Q≤M := by
  constructor
  · have hh : 0.022/f ≤ M-0.48 := (div_le_iff₀ d.fp).mpr
      (hp.trans (mul_le_mul_of_nonneg_left hx (by linarith only [hm])))
    linarith only [d.pc,d.fmax,hh]
  have hh : 0.011/j ≤ M-0.56 := (div_le_iff₀ d.jp).mpr
    (hq.trans (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hm)))
  linarith only [d.qmax,hh]

theorem close {e l:ℝ} (hd:j-f≤0.1) (w:Duple z f j A B P Q e l) : False := by
  rcases le_total j 0.25 with h|h
  · have ht : K z f j-f-j≤0.30 := by unfold K;linarith only [d.zp,d.jmin,hd]
    have hp := d.pc.trans (d.convex (by linarith only [d.jmin,hd]) (d.order.trans h))
    have hq := d.qc.trans (d.convex (by linarith only [d.jmin]) h)
    have hm := d.simple w (by norm_num : (0:ℝ)≤0.30) ht hp hq
    have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr d.jmin.le) (sub_nonneg.mpr h))
      (show 0≤2*j+2*(0.225+0.25)-1.332 by linarith only [d.jmin])
    linarith only [hm,d.area,d.endpoint hd,
      d.jmin,h,hc]
  rcases le_total j 0.402 with hh|hh
  · have ht : K z f j-f-j≤0.20 := by unfold K;linarith only [d.zp,h,hd]
    obtain ⟨hp,hq⟩ := d.mid_caps (x:=0.15) (M:=0.627)
      (by linarith only [h,hd]) h (by norm_num) (by norm_num) (by norm_num)
    have hm := d.simple w (by norm_num : (0:ℝ)≤0.20) ht hp hq
    have hc := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hh))
      (show 0≤2*j+2*(0.25+0.402)-1.332 by linarith only [h])
    linarith only [hm,d.area,d.endpoint hd,h,hh,hc]
  have ht : K z f j-f-j≤0 := by unfold K;linarith only [d.zp,hh,hd]
  have hf : 0.302≤f := by linarith only [hh,hd]
  obtain ⟨hp,hq⟩ := d.mid_caps (M:=0.588) hf hh (by norm_num) (by norm_num) (by norm_num)
  have he := mul_le_mul d.lower.le (pow_le_pow_left₀ (by norm_num) hf 2) (sq_nonneg _) d.pos.le
  linarith only [d.simple w le_rfl ht hp hq,d.area,he]

#print axioms close
end Side
end Colouring.Continuum.Residual.Localize.Child
