module

public import SharpCubicRows

@[expose] public section


/-! R11. A quartic remainder identity gives a uniform tangent
minorant and an explicit estimate at each endpoint. -/
noncomputable section
namespace Colouring.Continuum.Residual.Cubic
variable {N z e κ h H ν d w : ℝ} {n : ℕ}

lemma tangent (hh : 0 ≤ H) (hh' : H≤0.068)
    (hz : 0≤z) (hz' : z≤1/3) (hw : 0≤w) (hw' : w≤1/3) (ha : 0.093≤A H ν d) :
    P H w ν d+Cubic.slope H w ν d*(z-w)+0.04*(z-w)^2 ≤ P H z ν d := by
  let x := 1+H+z
  let y := 1+H+w
  have hx : 0≤x := by unfold x;positivity
  have hy : 0≤y := by unfold y;positivity
  have hx' : x≤1.402 := by unfold x;linarith only [hh',hz']
  have hy' : y≤1.402 := by unfold y;linarith only [hh',hw']
  have hk : 0.04≤A H ν d+(z+2*w)*(1+H)/96-0.03537/8*(x^2+2*x*y+3*y^2) := by
    linarith only [ha,pow_le_pow_left₀ hx hx' 2,pow_le_pow_left₀ hy hy' 2,
      mul_le_mul hx' hy' hy (by norm_num),show 0≤(z+2*w)*(1+H) by positivity]
  unfold P Cubic.slope
  unfold x y at hk
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (z-w))]

namespace Inputs
variable (a:Inputs N z e κ h n)
include a

lemma coarse_step {n₀ z₀ m : ℝ} (b : Row n₀ z₀ ν d m) (hn:n₀≤N) (hz:z≤z₀)
    (h₀:0.053≤H) (h₁:H≤0.068) (ha : 0.093≤A H ν d) (he:ℝ)
    (hQ : he≤Q N z e-Q₀)
    (hp : 0 < he+P H 0.16 ν d-6.25*(Cubic.slope H 0.16 ν d)^2) : H<h := by
  have hh := tangent (by linarith only [h₀]) h₁ a.zp.le a.zcap (by norm_num)
    (by norm_num) ha (w:=0.16)
  apply a.force (a.at_zero (b.low.trans hn))
  linarith only [a.row_G b hn hz h₀ h₁,hQ,hp,hh,
    sq_nonneg (0.2*(z-0.16)+2.5*Cubic.slope H 0.16 ν d)]

lemma fine_step (hn:3.90≤N) (hz:z≤0.165)
    (h₀:0.053≤H) (h₁:H≤0.068) (ha : 0.093≤A H 1.74 0.45)
    (hw : 0≤w) (hw' : w≤1/3) (hp : 0<P H w 1.74 0.45)
    (hs : Cubic.slope H w 1.74 0.45≤0) (hc : z≤w) : H<h := by
  have hh := tangent (by linarith only [h₀]) h₁ a.zp.le a.zcap hw hw' ha
  apply a.force (a.at_zero (fine.low.trans hn))
  linarith only [a.row_G fine hn hz h₀ h₁,a.floor,hp,hh,sq_nonneg (z-w),
    mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr hc)]

lemma coarse_height (hh : h≤0.068) : 0.053<h := by
  refine a.coarse_step coarse (a.first_N hh).le a.zcap le_rfl (by norm_num)
    (by norm_num [A,corr]) 0 (sub_nonneg.mpr a.floor) ?_
  norm_num [P,Cubic.slope,Q₀,base,A,corr]

lemma coarse_z (hh : h≤0.068) : z<0.165 :=
  (a.shell (a.charge a.cap (s:=6/49) (by norm_num)) (by norm_num)
    (show (0:ℝ)≤0.053 by norm_num) (by norm_num) (by norm_num)).resolve_left
      (a.coarse_height hh).not_gt

lemma large_parent (hh : h≤0.068) : 3.90<N := by
  by_contra! h₁
  have hQ : 0.00054≤Q N z e-Q₀ := by
    have hc := a.low_Q h₁ (a.coarse_z hh).le (t:=3.159) (by norm_num) (by norm_num)
    unfold Q₀
    linarith only [hc]
  exact hh.not_gt (a.coarse_step coarse (a.first_N hh).le a.zcap
    (by norm_num) le_rfl (by norm_num [A,corr]) _ hQ (by norm_num [P,Cubic.slope,Q₀,base,A,corr]))

lemma fine_height (hh : h≤0.068) : 0.056<h :=
  a.coarse_step fine (a.large_parent hh).le (a.coarse_z hh).le
    (by norm_num) (by norm_num) (by norm_num [A,corr]) 0 (sub_nonneg.mpr a.floor)
    (by norm_num [P,Cubic.slope,Q₀,base,A,corr])

#print axioms fine_height
end Inputs
end Colouring.Continuum.Residual.Cubic
