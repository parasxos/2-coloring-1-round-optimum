module

public import SharpChildWindow

@[expose] public section


/-! W13. Two strict inequalities on the payment rule out a large
reversal. The case where the displacement vanishes is included. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Child
variable {z f j A B x m W : ℝ}

namespace Shift
variable (d:Shift z f j A B x m)
include d
theorem reversal (hd:0<f-j) (h₁:0.011<j*k z f j)
    (h₂:f*A+(j-0.011/K z f j)*B≤W) (h₃:j*(A+B)≤W)
    (hw:K z f j*W<j^2*k z f j*(f-j)) (hw':W<j*k z f j*(f-j)) : False := by
  let δ := f-j
  have he : K z f j=k z f j+δ := by
    unfold K k kw δ
    rw [max_eq_left (sub_pos.mp hd).le];ring
  have hk := d.kp
  have hu := d.kp'
  have hj := d.jp
  have hv : 0<V z f j A B δ := by
    have hc : C z f j δ = K z f j*f/(δ*j) := by
      unfold C
      rw [show K z f j-(j-f)-δ=K z f j by unfold δ;ring]
      have hδ : 0<δ := hd
      field_simp
      unfold δ;ring
    unfold V
    rw [hc,delta,max_eq_left hd.le]
    apply pos_of_mul_pos_left _ (mul_pos (show 0<δ from hd) hj).le
    rw [sub_mul _ (A*_ ) (δ*j),mul_assoc A,div_mul_cancel₀ _ (mul_pos (show 0<δ from hd) hj).ne']
    have hh := mul_le_mul_of_nonneg_left h₂ hu.le
    have hu' := congrArg (fun t => B*t) (div_mul_cancel₀ (0.011:ℝ) hu.ne')
    have h₀ : δ*j≤K z f j*j-0.011 := by
      rw [he];linarith only [h₁]
    have hq := mul_le_mul_of_nonneg_right h₀ d.gb
    change K z f j*W<j^2*k z f j*δ at hw
    rw [show K z f j-δ=k z f j by linarith only [he]]
    unfold δ at hq hw ⊢
    linarith only [hq,hw,hh,hu']
  have hx := d.early (show 0<δ from hd) hv
  have hc : B/(K z f j-x)≤B/k z f j :=
    div_le_div_of_nonneg_left d.gb hk (by linarith only [he,hx])
  have ht : A+K z f j*(B/k z f j)<j*δ := by
    apply lt_of_mul_lt_mul_left _ (mul_pos hj hk).le
    have hi := (mul_le_mul_of_nonneg_left h₃ hu.le).trans_lt hw
    rw [show f-j=δ from rfl] at hi
    have ha := mul_nonneg (mul_nonneg hj.le d.ga) (show 0≤K z f j-k z f j by linarith only [he,hd])
    linarith only [hi,ha,congrArg (fun t => j*K z f j*t) (div_mul_cancel₀ B hk.ne')]
  have hr : 0< x+B/k z f j-δ := by unfold δ;linarith only [hc,d.range]
  rcases le_total j x with h|h
  · have hh := mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr h)
    have hl := d.volume_upper
    unfold G at hl
    have hb := mul_nonneg (show 0≤K z f j-x by exact sub_nonneg.mpr d.high.le)
      (div_nonneg d.gb hk.le)
    unfold δ at hh ht
    linarith only [ht,hh,hl,hb,mul_le_mul_of_nonneg_left hc d.low]
  have hl := d.volume_upper
  unfold G at hl
  have hh := mul_nonneg (sub_nonneg.mpr h) hr.le
  have ht' : A+j*(B/k z f j)<j*δ := by
    rcases le_total j (K z f j) with hm|hm
    · exact lt_of_le_of_lt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hm
        (div_nonneg d.gb hk.le))) ht
    apply lt_of_mul_lt_mul_left _ hk.le
    have ha := mul_nonneg (show 0≤j-k z f j by unfold δ at he;linarith only [he,hm,hd]) d.ga
    unfold δ
    linarith only [h₃,hw',ha,congrArg (fun t => j*t) (div_mul_cancel₀ B hk.ne')]
  unfold δ at hh ht'
  linarith only [ht',hh,hl,mul_le_mul_of_nonneg_left hc d.low]

#print axioms reversal
end Shift
end Colouring.Continuum.Residual.Localize.Child
