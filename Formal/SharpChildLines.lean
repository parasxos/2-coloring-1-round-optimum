module

public import SharpChildSupports

@[expose] public section


/-! W13. The short-arm test needs four affine bounds on the total
budget divided by the first arm. The last two switch at .39.
The supporting planes are used only through rational linear arithmetic. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
open Colouring.Continuum.Residual.Localize.Child
variable {N z h e κ H i j A B x m : ℝ}
namespace Given
variable (d:Given N z h e κ H i j A B)
include d

lemma first_line_cap : credit i j h H z e < i*(0.065*(i-z-0.065)) := by
  have ha := d.tangent 0.116 0 (by norm_num)
  have hb := d.tangent 0.118 0 (by norm_num)
  norm_num at ha hb
  linarith only [ha,hb,d.bilinear 0.235,
    d.left_support 0.116 0.235 0.33 (by norm_num) (by norm_num),
    d.left_support 0.116 0.245 0.32 (by norm_num) (by norm_num),
    d.left_support 0.112 0.245 0.33 (by norm_num) (by norm_num)]

lemma second_line_cap : credit i j h H z e < i*(0.12*(i-z-0.12)) := by
  have ha := d.tangent 0.122 0.03 (by norm_num)
  have hb := d.tangent 0.124 0.03 (by norm_num)
  norm_num at ha hb
  linarith only [ha,hb,d.bilinear 0.21,
    d.left_support 0.12 0.225 0.33 (by norm_num) (by norm_num),
    d.left_support 0.12 0.225 0.34 (by norm_num) (by norm_num),
    d.left_support 0.116 0.235 0.33 (by norm_num) (by norm_num)]

lemma lower_line_cap : credit i j h H z e < i*(0.106*(i-z-0.125)) := by
  have ha := d.tangent 0.12 0.03 (by norm_num)
  have hb := d.tangent 0.122 0.03 (by norm_num)
  norm_num at ha hb
  linarith only [ha,hb,d.bilinear 0.215,
    d.left_support 0.116 0.225 0.34 (by norm_num) (by norm_num),
    d.left_support 0.12 0.225 0.34 (by norm_num) (by norm_num),
    d.left_support 0.116 0.235 0.33 (by norm_num) (by norm_num)]

lemma upper_line_cap (hj:0.39≤j) : credit i j h H z e < i*(0.075*(i-z-0.134)) := by
  have ha := d.tangent 0.116 0.03 (by norm_num)
  have hb := d.tangent 0.118 0.03 (by norm_num)
  norm_num at ha hb
  linarith only [ha,hb,hj,d.bilinear 0.21,d.bilinear 0.215,
    d.left_support 0.112 0.225 0.39 (by norm_num) (by norm_num),
    d.right_support 0.112 0.39 0.225 (by norm_num) (by norm_num)]

lemma low_line_cap (hj:0.25≤j) : A+0.534*B<0.12*(2*(i-z)-j+h) := by
  have ha := d.tangent 0.126 0.06 (by norm_num)
  norm_num at ha
  have hn : 0≤credit i j h H z e := (mul_nonneg d.ip.le d.ga).trans d.shellA
  linarith only [ha,d.midpoint,d.gb,hn,d.budget _ hj,
    d.left_support 0.12 0.225 0.38 (by norm_num) (by norm_num),
    d.left_support 0.116 0.225 0.39 (by norm_num) (by norm_num),
    d.right_support 0.12 0.38 0.225 (by norm_num) (by norm_num),
    d.right_support 0.116 0.39 0.225 (by norm_num) (by norm_num)]

#print axioms first_line_cap
#print axioms second_line_cap
#print axioms lower_line_cap
#print axioms upper_line_cap
#print axioms low_line_cap
end Given
end Colouring.Continuum.Residual.Localize
