module

public import SharpChildFar
public import SharpChildSmall

@[expose] public section


/-! W10. The six remaining rational comparisons. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z c f j A B P Q:ℝ}
namespace Side
variable (d:Side z c f j A B P Q)
include d

lemma product_floor {p v t:ℝ} (hp:0<p) (hv:0<v) (hf:p≤f)
    (hk:v≤kw z j) (ht:t≤j+kw z j) :
    t*mark v p ≤ (j+kw z j)*mark (kw z j) f := by
  refine mul_le_mul ht ?_ (by unfold mark;positivity) (add_pos d.jp d.pos).le
  unfold mark
  rw [div_le_div_iff₀ (add_pos hp hv) (add_pos d.fp d.pos)]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul hk hf hp.le d.pos.le)
      (mul_nonneg d.fp.le hp.le),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hf 2) (mul_nonneg d.pos.le hv.le)]

lemma high_cost {x y t:ℝ} (hd:0.106≤j-f) (hx:x≤f) (hy:y≤j)
    (hp:0.01462-0.03307*y≤x*t) (ht:0.00511≤t) : A+B<t := by
  by_contra! h
  have he := mul_le_mul_of_nonneg_left h (add_pos d.fp d.zp).le
  linarith only [he,d.high hd,hp,hy,mul_le_mul_of_nonneg_right hx (show 0≤t by linarith only [ht]),
    mul_le_mul_of_nonneg_left ht d.zp.le]

lemma minSum : 0.50995 ≤ j+kw z j := by linarith only [d.lower,d.lower']

theorem far {e l:ℝ} (hd:0.1<j-f) (w:Duple z f j A B P Q e l) : False := by
  rcases le_or_gt j 0.39 with h|h
  · obtain ⟨hp,hq⟩ := d.mild hd h
    have hk : 0.152≤kw z j := by linarith only [d.lower',h]
    have ht : 0.542≤j+kw z j := by linarith only [d.lower',h]
    rcases le_total f 0.176 with hf|hf
    · have h₀ : K z f j-f-j≤0.224 := by unfold K;linarith only [d.zp,d.fmin,hd]
      have he := d.product_floor (by norm_num) (by norm_num) d.fmin.le hk ht
      conv_lhs at he => norm_num [mark]
      linarith only [he,d.strong w (by norm_num) h₀ hp hq,d.low hd hf]
    have h₀ : K z f j-f-j≤0.096 := by unfold K;linarith only [d.zp,hf,hd]
    have he := d.product_floor (by norm_num) (by norm_num) hf hk ht
    conv_lhs at he => norm_num [mark]
    linarith only [he,d.strong w (by norm_num) h₀ hp hq,d.area]
  obtain ⟨hp,hq⟩ := d.steep hd h
  have hv : 0.16≤f := by linarith only [h,d.diff]
  have h₀ : K z f j-f-j≤0 := by unfold K;linarith only [h,hv,d.zp]
  have hh := d.strong w le_rfl h₀ hp hq
  rcases le_total (j-f) 0.106 with hu|hu
  · have he := d.product_floor (p:=0.284) (by norm_num) (by norm_num)
      (by linarith only [h,hu]) d.lower.le d.minSum
    conv_lhs at he => norm_num [mark]
    linarith only [he,hh,d.area]
  rcases le_total j 0.40 with hj|hj
  · have he := d.product_floor (v:=0.132) (t:=0.532) (by norm_num) (by norm_num) hv
      (by linarith only [d.lower',hj]) (by linarith only [d.lower',hj])
    have ht : A+B<0.0098 := by
      rcases le_total f 0.176 with hf|hf
      · linarith only [d.low hd hf]
      exact d.high_cost hu hf h.le (by norm_num) (by norm_num)
    conv_lhs at he => norm_num [mark]
    linarith only [he,hh,ht]
  rcases le_total j 0.41 with ht|ht
  · have hf : 0.17≤f := by linarith only [hj,d.diff]
    have he := d.product_floor (v:=0.112) (t:=0.522) (by norm_num) (by norm_num) hf
      (by linarith only [d.lower',ht]) (by linarith only [d.lower',ht])
    have ha := d.high_cost (t:=0.0082) hu hf hj (by norm_num) (by norm_num)
    conv_lhs at he => norm_num [mark]
    linarith only [he,hh,ha]
  have hf : 0.18≤f := by linarith only [ht,d.diff]
  have he := d.product_floor (by norm_num) (by norm_num) hf d.lower.le d.minSum
  have ha := d.high_cost (t:=0.006) hu hf ht (by norm_num) (by norm_num)
  conv_lhs at he => norm_num [mark]
  linarith only [he,hh,ha]

theorem only_one {e l:ℝ} (w:Duple z f j A B P Q e l) : False :=
  (le_or_gt (j-f) 0.1).elim (fun h => d.close h w) (fun h => d.far h w)

#print axioms only_one
end Side
end Colouring.Continuum.Residual.Localize.Child
