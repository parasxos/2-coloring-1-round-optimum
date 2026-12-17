module

public import TreeDisplacement

@[expose] public section


/-! W15. The displacement loss uses the positive G contribution in the
original order, but can discard it after reversal. -/

noncomputable section
namespace Colouring.Weighted.Top

variable {d : Top}

lemma sum_bound (d : Top) : d.f+d.b = d.j+d.ξ := by
  rw [f,j,ξ,D]; ring

lemma exterior_ratio {y : ℝ} (hb : 0 ≤ d.b) (hj : 0.225 ≤ d.j)
    (hj' : d.j ≤ 0.457) (hk : 0.29 ≤ d.K) (hξ : d.ξ ≤ 0.07)
    (hypos : 0 ≤ y) (hy : y ≤ d.f+0.133) : y*d.b/(d.K*d.j) ≤ 0.83 := by
  have hp : 0 < d.j := by linarith only [hj]
  have h₀ : 0 ≤ d.f+0.133 := hypos.trans hy
  have hm : 4*y*d.b ≤ (d.j+0.203)^2 := by
    have hl : (d.f+0.133+d.b)^2 ≤ (d.j+0.203)^2 := pow_le_pow_left₀ (add_nonneg h₀ hb)
      (by linarith only [d.sum_bound,hξ]) _
    linarith only [hl,sq_nonneg (d.f+0.133-d.b),mul_le_mul_of_nonneg_right hy hb]
  apply (div_le_iff₀ (mul_pos (by linarith only [hk]) hp)).mpr
  linarith only [hm,mul_le_mul_of_nonneg_right hk hp.le,mul_nonneg (sub_nonneg.mpr (show 0.0998 ≤ d.j by linarith only [hj]))
    (sub_nonneg.mpr hj')]

namespace Valid
variable (h : d.Valid)
include h

lemma loss {y : ℝ} (hy : 0 ≤ y) (hk : 0 < d.K) :
    (d.K+y)*d.ξ-d.G ≤ (1+y/d.K)*d.B+
      ((1+y/d.K)*((d.P-d.j)/d.j)+y*d.b/(d.K*d.j))*d.A := by
  let w := 1+y/d.K
  have hw : 1 ≤ w := le_add_of_nonneg_right (div_nonneg hy hk.le)
  have he : w*d.K = d.K+y := by unfold w; field_simp
  have hb := h.bp
  have hj := h.jp
  have hp : 0 ≤ w*(1+d.P/d.b)-1 := sub_nonneg.mpr
    (one_le_mul_of_one_le_of_one_le hw (le_add_of_nonneg_right (div_nonneg h.pp hb.le)))
  have hg : d.G ≤ d.b*d.A/d.j := (le_div_iff₀ hj).mpr (by rw [mul_comm]; exact h.charged)
  calc
    _ = w*(d.K*d.ξ)-d.G := by rw [← he,mul_assoc]
    _ ≤ w*(d.B-d.A)+(w*(1+d.P/d.b)-1)*d.G := by
      linarith only [mul_le_mul_of_nonneg_left h.displacement (zero_le_one.trans hw)]
    _ ≤ w*(d.B-d.A)+(w*(1+d.P/d.b)-1)*(d.b*d.A/d.j) := by
      exact add_le_add_right (mul_le_mul_of_nonneg_left hg hp) _
    _ = _ := by unfold w; field_simp; ring

theorem R4 {y y₀ m : ℝ} (hy : 0 ≤ y) (hy' : y ≤ y₀) (hy₀ : y₀ ≤ d.f+0.133)
    (hj : 0.225 ≤ d.j) (hj' : d.j ≤ 0.457) (hk : 0.29 ≤ d.K)
    (hm : 0 < m) (hm' : m ≤ d.j-d.b) (hξ : d.ξ ≤ 0.07) :
    (d.K+y)*d.ξ-d.G ≤ (1+y₀/d.K)*(d.B+max (d.P-d.j) 0/m*d.A)+0.83*d.A := by
  have hk' : 0 < d.K := by linarith only [hk]
  have hp := exterior_ratio h.bp.le hj hj' hk hξ hy (hy'.trans hy₀)
  have hw : 1+y/d.K ≤ 1+y₀/d.K := by gcongr
  have h₀ : (d.P-d.j)/d.j ≤ max (d.P-d.j) 0/m := by
    have hjm : m ≤ d.j := by linarith only [hm',h.bp]
    exact div_le_div₀ (le_max_right _ _) (le_max_left _ _) hm hjm
  have h₁ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1+y/d.K by positivity)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hw (div_nonneg (le_max_right _ _) hm.le))
  exact (h.loss hy hk').trans (by
    linarith only [mul_le_mul_of_nonneg_right (add_le_add h₂ hp) h.ap,
      mul_le_mul_of_nonneg_right hw h.Bp])

theorem R5 (hp : d.P = d.t+d.B/d.f) (hf : 0.189 ≤ d.f)
    (hc : d.c ≤ 0.161) (hξ : d.ξ ≤ 0.07) :
    d.K*d.ξ ≤ d.B+((0.231+d.B/d.f)/(d.f-0.07))*d.A := by
  have hf' : 0 < d.f := by linarith only [hf]
  have hm : 0 < d.f-0.07 := by linarith only [hf]
  have hj : d.f-0.07 ≤ d.j := by linarith only [d.sum_bound,hξ,h.bp]
  have h₁ : d.P+d.b-d.j ≤ 0.231+d.B/d.f := by
    have hh := d.sum_bound
    rw [f] at hh
    linarith only [hh,hp,hξ,hc]
  have h₂ := div_le_div₀ (add_nonneg (by norm_num : (0:ℝ) ≤ 0.231) (div_nonneg h.Bp hf'.le)) h₁ hm hj
  exact h.R3.2.trans (add_le_add_right (mul_le_mul_of_nonneg_right h₂ h.ap) _)

#print axioms R4
#print axioms R5
end Valid
end Colouring.Weighted.Top
