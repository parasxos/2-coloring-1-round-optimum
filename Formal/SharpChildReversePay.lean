module

public import SharpChildTiny

@[expose] public section


/-! W13. The Euler inequality at the corner of the reversed region
provides a strictly positive margin for the ordered test. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
namespace Given
variable (d:Given N z h e κ H i j A B)
include d

lemma reverse_lambda : 0.091<j-A/(h*j/(j+z)) := by
  have hr : 0<h*j/(j+z) := div_pos (mul_pos d.hp d.jp) (add_pos d.jp d.zp)
  rw [lt_sub_comm,div_lt_iff₀ hr]
  have step (p q r a:ℝ) (hp:p≤j) (hq:q≤h) (hz:z≤r) (ha:A≤a)
      (hp':0.091<p) (hq':0<q) (hr':0<r) (he:a<(p-0.091)*(q*p/(p+r))) :
      A < (j-0.091)*(h*j/(j+z)) := by
    have hu : 0<p := by linarith only [hp']
    have hv : q*p/(p+r) ≤ h*j/(j+z) := by
      rw [mul_div_assoc,mul_div_assoc]
      apply mul_le_mul hq _ (by positivity) d.hp.le
      rw [div_le_div_iff₀ (add_pos hu hr') (add_pos d.jp d.zp)]
      linarith only [mul_le_mul hz hp hu.le hr'.le]
    exact (ha.trans_lt he).trans_le (mul_le_mul (sub_le_sub hp le_rfl) hv
      (by positivity) (by linarith only [hp',hp]))
  rcases le_or_gt 0.26 j with hj|hj
  · exact step 0.26 0.084 0.068 0.011 hj d.high.le d.narrow.le d.first_width.le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt z 0.025 with hz|hz
  · exact step 0.225 0.0949 0.025 0.011 d.jmin.le
      (by linarith only [d.midpoint,d.coarse,hz,d.zp]) hz d.first_width.le
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have he : A≤0.002 := by
    by_contra! h'
    have hh := pow_le_pow_left₀ (show (0:ℝ)≤0.18295 by norm_num)
      (show 0.18295≤1/2-H/2+z/4-j by linarith only [hz,hj,d.capH]) 2
    have hw := mul_le_mul (show H+0.0125≤h+z by linarith only [d.midpoint,hz])
      (add_le_add h'.le hh) (by positivity) d.cp.le
    linarith only [hw,d.strong_approx,hz,d.capH]
  exact step 0.225 0.084 0.068 0.002 d.jmin.le d.high.le d.narrow.le he
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem reversed_caps (w:Shift z j (i-z) B A x m) :
    EndpointCaps z (h+z) j (i-z) B A x m (h*j/(j+z)) 0 := by
  have hh : x<0.065 ∧ x+A/(K z j (i-z)-x)<0.07 := by
    rcases le_total 0.25 j with hj|hj
    · exact (d.second_window hj w).limit w
    have he := (d.tiny_right hj w).limit w
    exact ⟨he.1,he.2.1⟩
  have he := d.reverse_lambda
  have hr : 0<h*j/(j+z) := div_pos (mul_pos d.hp d.jp) (add_pos d.jp d.zp)
  have hd : i-z-j+x+A/(K z j (i-z)-x)<0.115 := by linarith only [hh.2,d.difference_lower]
  exact ⟨w,hh.1,hh.2,by linarith only [he],
    by linarith only [d.icap,d.lower,mul_lt_mul_of_pos_left hd w.jp,
      mul_lt_mul_of_pos_left he (add_pos w.jp d.cp)],
    by linarith only [hd,d.jmin,hr],by linarith only [hh.2,d.jmin]⟩

#print axioms reversed_caps
end Given
end Colouring.Continuum.Residual.Localize
