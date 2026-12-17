module

public import SharpEndpointTrim
public import TreeProjectionBudget

@[expose] public section


/-! The wide terminal case is impossible. The tie cost first gives a
concave quadratic in q. A rational tangent to the reciprocal deletion
factor bounds its maximum by a cubic in t. -/

namespace Colouring.Sharp.BandData
variable {q t u a b A B e X κ : ℝ} (h : BandData q t u a b A B e X κ)
include h

theorem wide_impossible (ht : t ≤ b) (hB : B=0)
    (hW : 1 ≤ (t+b)*(3-4*t+2*t^2))
    (hc : κ + (t*b*(1-b-t)-b*B-t*(b-t)*(e-b)) ≤
      2*(q*t*u-t*A-(q-A/u)*B)) : False := by
  have hp := h.kv.trans_le h.charge
  unfold cut at hp
  have hw := (product_component (add_pos h.tp h.bpo) (sub_pos.mpr h.bq) h.up
    (by linarith only [h.sum]) (by linarith only [hp])).2
  have hf : 0 < 3-4*t+2*t^2 := by linarith only [sq_nonneg (1-t)]
  have hs : t < 0.17 := by
    by_contra! h'
    have hh := mul_nonneg (sub_nonneg.mpr h') (show 0 ≤ 2-0.17-t by linarith only [hw,ht])
    linarith only [mul_lt_mul_of_pos_right hw hf,hh,hW]
  have hl : 0.33+0.44*t ≤ t+b := by
    apply le_of_mul_le_mul_right _ hf
    linarith only [hW,mul_nonneg (sq_nonneg t) (show 0 ≤ 1.1-0.88*t by linarith only [hs])]
  have he : e ≤ q-t := by simpa [hB] using h.edge
  have hk : κ ≤ t*(2-t-b)^2/8-t^2*(1-2*t) := by
    rw [hB,h.sum] at hc
    simp only [mul_zero] at hc
    have hh := mul_le_mul_of_nonneg_left he (mul_nonneg h.tp.le (sub_nonneg.mpr ht))
    linarith only [hc,hh,mul_nonneg h.tp.le h.Ap,
      mul_nonneg h.tp.le (sq_nonneg (4*q-(2-3*t+b)))]
  have hk' : κ ≤ t*(1.67-0.44*t)^2/8-t^2*(1-2*t) := by
    have hh := mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ 3.67-0.44*t-(t+b) by
      linarith only [hs,hw])
    linarith only [hk,mul_nonneg h.tp.le hh]
  have hg : 0 ≤ 0.3486125-1.1837*(0.17+t)+2.0242*(0.17^2+0.17*t+t^2) := by
    linarith only [hs,h.tp,sq_nonneg t]
  linarith only [hk',h.kv,mul_nonneg (sub_nonneg.mpr hs.le) hg]

theorem tiny (hA : (q-b)*b < A) : b < 0.05 := by
  have hd : 0.392*q*b < 0.046*q*0.42 := by
    linarith only [mul_lt_mul_of_pos_right h.qgap h.bpo,hA,h.area_cap,
      mul_lt_mul_of_pos_left (show u < 0.42 by linarith only [h.sum,h.low]) h.qp]
  apply lt_of_mul_lt_mul_left _ h.qp.le
  linarith only [hd,h.qp]

#print axioms wide_impossible
end Colouring.Sharp.BandData
