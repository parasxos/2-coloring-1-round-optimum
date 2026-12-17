module

public import TreeLossBounds
public import TreeEulerRefund

@[expose] public section


/-! Exact substitution into the two scalar discriminant estimates.
In the original order R denotes the baseline (5) without its Euler term.
In the reverse order F is the baseline after its own Euler estimate.
The two applications do not share an Euler area term. -/

noncomputable section
namespace Colouring.Weighted.Top
variable {d : Top}

def y₀ (d : Top) (z : ℝ) := d.f+z+0.4*d.c
def gap (d : Top) (z : ℝ) := d.y₀ z-(d.B+z*d.c)/d.f
def floor (d : Top) := max 0.12 (d.f-0.07)
def coeffA (d : Top) (z : ℝ) :=
  2.4+2*d.y₀ z/d.K+(1+d.y₀ z/d.K)*max (d.P-d.j) 0/d.floor
def coeffB (d : Top) (z X₀ : ℝ) := 2+d.y₀ z/d.K+X₀/d.f

namespace Valid
variable (h : d.Valid)
include h

theorem gaps {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 0.068)
    (hc : 0.10395 ≤ d.c) (hc' : d.c ≤ 0.161) (hf : 0.144 ≤ d.f) (hB : d.B ≤ 0.011) :
    0 < d.gap z ∧ d.gap z ≤ d.y₀ z ∧ d.y₀ z ≤ d.f+0.133 := by
  have hp : 0 < d.f := by linarith only [hf]
  have hc₀ : 0 ≤ d.c := by linarith only [hc]
  have hn := add_nonneg h.Bp (mul_nonneg hz hc₀)
  refine ⟨sub_pos.mpr ((div_lt_iff₀ hp).mpr ?_),sub_le_self _ (div_nonneg hn hp.le),?_⟩
  · have hy : 0.144+0.4*0.10395 ≤ d.y₀ z := by rw [y₀]; linarith only [hf,hz,hc]
    linarith only [mul_le_mul hy hf (by norm_num) (by linarith only [hy]),
      mul_le_mul hz' hc' hc₀ (by norm_num),hB]
  rw [y₀]; linarith only [hc',hz']

theorem original {z H Q T X₀ C₀ R : ℝ}
    (hz : 0 ≤ z) (hz' : z ≤ 0.068) (hc : 0.10395 ≤ d.c) (hc' : d.c ≤ 0.161)
    (hf : 0.144 ≤ d.f) (hB : d.B ≤ 0.011) (hj : 0.225 ≤ d.j)
    (hq : d.q ≤ 0.56) (hk : 0.29 ≤ d.K) (hm : 0.12 ≤ d.j-d.b) (hξ : d.ξ ≤ 0.07)
    (he : 0.22*z+0.00029+6*d.c*T^2+6*d.c*d.A ≤ 1.5*H-(24*Q-1))
    (hr : R+1.44*(1.5*H-(24*Q-1)) ≤ X₀*d.y₀ z-C₀) :
    R+1.44*(0.22*z+0.00029+6*d.c*T^2)-X₀*z*d.c/d.f-d.coeffA z*d.A-d.coeffB z X₀*d.B ≤
      (X₀-d.ξ-2*d.A/d.K)*d.gap z-(C₀+2.4*d.A+d.B+d.K*d.ξ-d.G) := by
  have hj' : d.j ≤ 0.457 := by rw [j]; linarith only [hq,hc]
  have hf₀ : 0 < d.floor := lt_of_lt_of_le (by norm_num : (0:ℝ) < 0.12) (le_max_left _ _)
  have hf₁ : d.floor ≤ d.j-d.b := max_le hm (by linarith only [d.sum_bound,hξ])
  obtain ⟨hy,hy',hy₀⟩ := h.gaps hz hz' hc hc' hf hB
  have hl := h.R4 hy.le hy' hy₀ hj hj' hk hf₀ hf₁ hξ
  have hw := reimburse h.ap hc he
  have hk' : 0 ≤ d.K := by linarith only [hk]
  have hp := mul_le_mul_of_nonneg_left hy' (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    h.ap) hk')
  have hx : X₀*d.gap z = X₀*d.y₀ z-X₀*z*d.c/d.f-X₀/d.f*d.B := by rw [gap]; ring
  unfold coeffA coeffB
  simp only [div_eq_mul_inv] at hl hp hx ⊢
  linarith only [hl,hp,hx,hr,hw]

theorem reverse {F Φ X U : ℝ} (hp : d.P = d.t+d.B/d.f)
    (hf : 0.189 ≤ d.f) (hc : d.c ≤ 0.161) (hξ : d.ξ ≤ 0.07)
    (hk : 0.29 ≤ d.K) (hx : X ≤ U)
    (he : F+0.89*d.B-(2+2*d.f/d.K)*d.A-1.4*d.B-X*d.B/d.f-(d.f+d.K)*d.ξ+d.G ≤ Φ) :
    F-(1+d.f/d.K)*(2+0.231/(d.f-0.07))*d.A-(2.4-0.89+U/d.f+d.f/d.K)*d.B-
      (1+d.f/d.K)/(d.f*(d.f-0.07))*d.A*d.B ≤ Φ := by
  have hk' : 0 < d.K := by linarith only [hk]
  have hf' : 0 < d.f := by linarith only [hf]
  have hr := mul_le_mul_of_nonneg_left (h.R5 hp hf hc hξ)
    (show 0 ≤ 1+d.f/d.K by positivity)
  have hm : (1+d.f/d.K)*(d.K*d.ξ) = (d.f+d.K)*d.ξ := by field_simp; ring
  rw [hm] at hr
  have hw := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx h.Bp) hf'.le
  simp only [div_eq_mul_inv,mul_inv_rev] at hr hw he ⊢
  linarith only [hr,hw,he,h.gp]

#print axioms original
#print axioms reverse
end Valid
end Colouring.Weighted.Top
