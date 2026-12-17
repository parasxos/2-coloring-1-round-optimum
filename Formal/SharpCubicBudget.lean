module

public import SharpCubicLow

@[expose] public section


/-! R11. Keep the displacement square in the binary comparison.
Two rational linear bounds avoid estimating derivatives. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
variable {N z e κ h H : ℝ} {n : ℕ}

namespace Inputs
variable (a:Inputs N z e κ h n)
include a

lemma budget : N*(e-z/2)^2/2 ≤ B N - B 3.92732 := by
  have he : B 3.92732 < 4*Q₀-1/6 := by norm_num [B,Q₀]
  linarith only [B_id N z e,a.floor,he]

lemma upper_N : N≤3.92732 := by
  by_contra! h
  have he := a.budget
  rw [B_simple,B_simple] at he
  have hf : 0 < (e-z/2)^2 := sq_pos_of_pos (by linarith only [a.e_floor,a.zp])
  linarith only [he,far (by norm_num) h.le,mul_pos (show 0<N by linarith only [a.lo]) hf]

lemma kappa_linear (hn : 3.70≤N) : κ ≤ 0.03537+0.003*(3.92732-N) := by
  have he : (N-1)^2/4 ≤ (0.03537+0.003*(3.92732-N))*N^3 := by
    let y := 3.92732-N
    have hp : 0≤y := sub_nonneg.mpr a.upper_N
    have hy : y≤1 := by unfold y;linarith only [hn]
    have h₃ : y^3 ≤ y^2 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hy (sq_nonneg y)
    have h₄ : y^4 ≤ y^3 := by simpa [pow_succ] using mul_le_mul_of_nonneg_left hy (pow_nonneg hp 3)
    rw [show N = 3.92732-y by unfold y; ring]
    linarith only [hp,h₃,h₄,sq_nonneg y]
  apply le_of_mul_le_mul_right _ (pow_pos (show 0<N by linarith only [hn]) 3)
  linarith only [a.kappa,sq_nonneg (e-z/2),he]

lemma at_zero (hn : 3.70≤N) : 0<G N z e κ 0 := by
  have hz := a.zp
  have h₃ : z^3 ≤ z^2/3 := by linarith only [mul_le_mul_of_nonneg_left a.zcap (sq_nonneg z)]
  have h₄ : z^4 ≤ z^3/3 := by linarith only [mul_le_mul_of_nonneg_left a.zcap (pow_nonneg hz.le 3)]
  have hd : 0≤D N z 0 := a.D_floor a.lo a.zcap le_rfl (by norm_num) (by norm_num)
  have he := mul_le_mul_of_nonneg_right
    (show κ ≤ 0.0361 by linarith only [hn,a.kappa_linear hn]) (show 0≤(1+z)^4 by positivity)
  have hf := a.floor
  unfold Q₀ at hf
  unfold G base
  linarith only [hf,h₃,h₄,he,mul_nonneg hd (sq_nonneg (e-3*z/4)),
    mul_le_mul_of_nonneg_right hn (sq_nonneg z),sq_nonneg (z-0.17),sq_nonneg z,hz]

lemma slope {n₀:ℝ} (hl:3.70≤n₀) (hn:n₀≤N) :
    (n₀-1)*(n₀-3)/8*(3.92732-N) ≤ B N-B 3.92732 := by
  have hc : (n₀-1)*(n₀-3) ≤ (N-1)*(N-3) :=
    mul_le_mul (sub_le_sub_right hn 1) (sub_le_sub_right hn 3) (by linarith only [hl])
      (by linarith only [hl,hn])
  unfold B
  linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr a.upper_N),
    mul_nonneg (sq_nonneg (3.92732-N)) (show 0≤2*N+3.92732-6 by linarith only [hl,hn])]

end Inputs
end Colouring.Continuum.Residual.Cubic
