module

public import SharpWeightedDirection

@[expose] public section


/-! W08. The two supporting planes combine to constrain the signed
difference. The final cubic comparison is polynomial. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize

private lemma exclude {C R Q V:ℝ} (hc:0<C) (hq:0<Q) (hv:0<V) (hr:V<C^2*R)
    (hu:0.13458*R+0.31604*C≤Q) (hw:Q^3<0.09072*V) : False := by
  have he := mul_nonneg (sq_nonneg (3*0.31604*C-2*Q))
    (show 0≤3*0.31604*C+Q by positivity)
  linarith only [he,hr,mul_le_mul_of_nonneg_left hu (sq_nonneg C),hw,hv]

variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a

private lemma cubic_limit :
    (0.05717+0.1622*z+0.072*z^2)^3 < 0.09072*(0.0020639+0.017695*z+0.062*z^2) := by
  have hw (n:ℕ) := mul_le_mul_of_nonneg_right a.narrow.le (pow_nonneg a.zp.le n)
  linarith only [a.zp,hw 1,hw 2,hw 3,hw 4,hw 5]

lemma difference_upper : j+z-i<0.23 := by
  by_contra! h'
  have hu := plane (H:=H) (μ:=0) (s:=0.405) 0.115 0.217 a.ip a.jp (by norm_num) le_rfl
    (by linarith only [a.left.2,a.hp])
  have hv := plane (H:=H) (μ:=0) (s:=0.217) 0.115 0.405 a.jp a.ip (by norm_num) le_rfl
    (by linarith only [a.right_bound,a.cp])
  have hp := a.zp
  apply exclude a.cp (by positivity) (by positivity) a.product _ a.cubic_limit
  linarith only [hu,hv,h',a.shape,a.midpoint,a.zp,a.cp,mul_pos a.ip a.jp,a.hp]

#print axioms difference_upper
end Given
end Colouring.Continuum.Residual.Localize
