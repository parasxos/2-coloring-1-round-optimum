module

public import SharpChildPlanes

@[expose] public section


/-! W11 and W12. When the two ordered limits agree and the upper
correction vanishes, the cuts are strictly ordered and the external
band is shorter than one fiftieth of the central length. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}

def axisConstant (N z h e j:ℝ) :=
  ((N-1-z)/2-h)*(1-e/z)-1/4-2*(h+z)^2+(j+h+z-1/2-2*(h+z))^2

def axisValue (N z h e i j A B:ℝ) :=
  (h+z)*((j+z-i)*(1-h-z-i-j)+B-A)-
    z*(A-1/4-2*(h+z)^2+(j+h+z-1/2-2*(h+z))^2)-
    ((N-1-z)/2-h)*(z-e)

namespace Given
variable (d:Given N z h e κ H i j A B)
include d
lemma axis_pos : 0.05 < axisConstant N z h e j := by
  have hh : 1.291<(N-1-z)/2-h := by linarith only [d.Nlo,d.narrow,d.cap]
  have hw : ((N-1-z)/2-h)*(e/z-3/4)≤9*z/32 := by
    have hz := d.zp
    field_simp
    linarith only [(abs_le.mp d.spacing).2]
  have hu := pow_le_pow_left₀ (show 0≤2*(h+z)-0.06 by linarith only [d.high,d.zp])
    (show 2*(h+z)-0.06≤ -(j+h+z-1/2-2*(h+z)) by linarith only [d.right_bound]) 2
  unfold axisConstant
  linarith only [hh,hw,hu,d.narrow,sq_nonneg (h+z-0.06)]

lemma axis_equation (h₁ : (1-i-j)*(j+z-i)=A-B) (h₂ : axisValue N z h e i j A B=0) :
    (h+z)^2*((i+h)-(j+h+z))=z*(A+axisConstant N z h e j) := by
  have hp := d.zp
  unfold axisValue at h₂
  unfold axisConstant
  field_simp
  linarith only [h₂,congrArg (fun t => (h+z)*t) h₁]

lemma axis_bounds (h₁ : (1-i-j)*(j+z-i)=A-B) (h₂ : axisValue N z h e i j A B=0) :
    j+h+z< i+h ∧ z<0.02 ∧
    j+h+z-A/(1-i-j)=i+h-B/(1-i-j) ∧
    j+h+z-A/(1-i-j)=((j+h+z)+(i+h))/2-(A+B)/(2*(1-i-j)) := by
  have he := d.axis_equation h₁ h₂
  have hh : 0< A+axisConstant N z h e j := by linarith only [d.ga,d.axis_pos]
  have ht := he.trans_gt (mul_pos d.zp hh)
  have hc : 0<1-i-j := by linarith only [d.kmin]
  refine ⟨sub_pos.mp (pos_of_mul_pos_right ht (sq_nonneg _)),?_,?_,?_⟩
  · have hs : z < 0.9*(h+z)^2 := by
      linarith only [mul_lt_mul_of_pos_left
        (show 0.05<A+axisConstant N z h e j by linarith only [d.ga,d.axis_pos]) d.zp,
        he,mul_le_mul_of_nonneg_left d.difference_lower.le (sq_nonneg (h+z))]
    have hw := hs.trans_le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ d.cp.le (add_le_add_left d.cap z) 2) (by norm_num))
    by_contra! h
    linarith only [h,hw,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr d.narrow.le)]
  · field_simp
    linarith only [h₁]
  field_simp
  linarith only [h₁]

#print axioms axis_equation
#print axioms axis_bounds
end Given
end Colouring.Continuum.Residual.Localize
