module

public import SharpChildSlice
public import TreeDiscriminant

@[expose] public section


/-! W16. Central-length units, original orientation. The variable W
is the shell budget. No interval information on the parent size or
strip ratio is used by the final three-dimensional cover. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Weighted

def P (k:ℝ) := 1/8-(k-1/2)^2/2
def slope (k d H:ℝ) := (3.78-2.42*k+0.82*d+2.92*(H+P k))/(H+(1-k)/2)
def poly (k d:ℝ) :=
  let x:=k-0.4
  0.095712-0.14088*x+x^2*(0.6192-0.918*x-0.73*x^2)+d*(0.41*x^2+0.118*x-0.5184+0.15*d)
def fee (k:ℝ) := 0.00325/k
def tilt (H z j:ℝ) := max (1/2-H/2+z/4-j) 0
def loss (k d H z:ℝ) := (k-2*H)*(d-z)^2/4-0.072*z^2
def amountA (k f i j c z B:ℝ) :=
  let Y:=i+0.4*c
  2.4+2*Y/k+(1+Y/k)*(c+0.07+(B+z*c)/f)/j-8.64*c
def amountB (k f i c h:ℝ) :=
  2+(i+0.4*c)/k+(1-k+h)/f
def cost (k d H f i j c h z B W:ℝ) :=
  let ea:=max (amountA k f i j c z B-slope k d H*(i-fee k)) 0
  let eb:=max (amountB k f i c h-slope k d H*(j-fee k)) 0
  min (0.013*(max ea eb)) (W*max (ea/(i-fee k)) (eb/(j-fee k)))
def gain (k d H f j c h z:ℝ) :=
  let linear:=0.784+0.94*H-0.69*k-0.01*d-1.9*z-(1-k+h)*c/f+1.44*0.22
  poly k d+z*linear+slope k d H*loss k d H z+1.44*(0.00029+6*c*(tilt H z j)^2)

structure Data (k d z H i j f c h B W:ℝ) : Prop where
  kp : 0.29 ≤ k
  ku : k ≤ 0.625
  dl : -0.045 ≤ d
  du : d ≤ 0.23
  zp : 0 ≤ z
  zu : z ≤ 0.068
  fe : f = ((1-k)-(d+z))/2
  ie : i = ((1-k)-(d-z))/2
  je : j = ((1-k)+(d-z))/2
  fl : 0.144 ≤ f
  il : 0.155 ≤ i
  jl : 0.225 ≤ j
  hl : 0.104+0.15*z ≤ H
  hu : H ≤ 0.1266
  hs : H ≤ P k+0.072*z^2/((0.104+0.15*z)+(1-k)/2)
  he : h = H-z/2
  ce : c = H+z/2
  hmax : h ≤ 0.125
  cmax : c ≤ 0.161
  bp : 0 ≤ B
  bu : B ≤ 0.011
  bw : B ≤ W/j
  wp : 0 ≤ W
  wd : W ≤ 0.00624-0.027*d
  wf : W ≤ 0.04842*f-0.00742+0.00635*z

variable {N z h e κ H i j A B : ℝ}
end Colouring.Continuum.Residual.Localize.Joint

namespace Colouring.Continuum.Residual.Localize.Given
open Joint
variable {N z h e κ H i j A B : ℝ}
variable (a:Given N z h e κ H i j A B)
include a

lemma budget_plane :
    credit i j h H z e < 0.00624-0.027*(j+z-i) := by
  have ha := a.tangent 0.120 0.03 (by norm_num)
  have hb := a.tangent 0.122 0.03 (by norm_num)
  norm_num at ha hb
  linarith only [ha,hb,a.difference_upper,
    a.left_support 0.116 0.215 0.4 (by norm_num) (by norm_num),
    a.left_support 0.116 0.215 0.41 (by norm_num) (by norm_num),
    a.right_support 0.116 0.41 0.215 (by norm_num) (by norm_num)]

lemma moving_center :
    credit i j h H z e + loss (1-i-j) (j+z-i) H z ≤
      (Joint.P (1-i-j)-H)*(H+(1-(1-i-j))/2) := by
  unfold loss Joint.P
  linarith only [a.upper_credit]

lemma center_bound :
    H ≤ Joint.P (1-i-j)+0.072*z^2/((0.104+0.15*z)+(1-(1-i-j))/2) := by
  have hp : 0<(0.104+0.15*z)+(1-(1-i-j))/2 := by linarith only [a.zp,a.ip,a.jp]
  have hl : 0.104+0.15*z ≤ H := by
    linarith only [a.estimate,pow_le_pow_left₀ (by norm_num) a.high.le 3,
      mul_nonneg a.cp.le (add_nonneg a.ga (sq_nonneg (1/2-H/2+z/4-j)))]
  have he := a.moving_center
  unfold loss at he
  have hw : 0≤credit i j h H z e := (mul_nonneg a.ip.le a.ga).trans a.shellA
  rcases le_total H (Joint.P (1-i-j)) with h|h
  · exact h.trans (le_add_of_nonneg_right (by positivity))
  rw [←sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [he,hw,mul_nonneg (show 0≤1-i-j-2*H by linarith only [a.sum])
    (sq_nonneg (j+z-i-z)),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hl)]

theorem joint_data :
    Data (1-i-j) (j+z-i) z H i j (i-z) (h+z) h B (credit i j h H z e) := by
  have hi : 0.155≤ i := by linarith only [a.left_bound,a.cap]
  exact ⟨a.kmin.le,by linarith only [hi,a.jmin],a.difference_lower.le,a.difference_upper.le,
    a.zp.le,a.narrow.le,by ring,by ring,by ring,a.fmin.le,hi,a.jmin.le,
    by linarith only [a.estimate,pow_le_pow_left₀ (by norm_num) a.high.le 3,
      mul_nonneg a.cp.le (add_nonneg a.ga (sq_nonneg (1/2-H/2+z/4-j)))],
    a.capH.le,a.center_bound,by linarith only [a.midpoint],by linarith only [a.midpoint],
    a.cap,a.upper.le,a.gb,a.second_width.le,(le_div_iff₀ a.jp).mpr ((mul_comm _ _).trans_le a.shellB),
    (mul_nonneg a.ip.le a.ga).trans a.shellA,a.budget_plane.le,a.upper_credit.trans a.low_plane.le⟩

#print axioms joint_data
end Colouring.Continuum.Residual.Localize.Given
