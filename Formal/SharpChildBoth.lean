module

public import SharpChildSide

@[expose] public section


/-! W10. The extra charge in the cap remains on the original side
under reversal. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize
variable {N z h e κ H i j A B : ℝ}
namespace Given
variable (a:Given N z h e κ H i j A B)
include a
open Colouring.Continuum.Residual.Localize.Child

lemma premium : B+z*(h+z)<0.022 := by
  linarith only [a.second_width,mul_le_mul a.narrow.le a.upper.le a.cp.le (by norm_num)]

lemma forward (hs: i-z≤j) :
    Side z (h+z) (i-z) j A B (i+h+(B+z*(h+z))/(i-z)) (j+h+z+A/j) := by
  have hp : 0< i-z := by linarith only [a.fmin]
  have hw := div_le_div_of_nonneg_right a.first_width.le a.jp.le
  refine ⟨a.zp,a.narrow,a.cp,a.upper,by linarith only [a.coarse,a.zp,a.midpoint],
    a.fmin,a.jmin,by linarith only [a.left.2],by linarith only [a.right_bound],hs,
    by linarith only [a.difference_upper],by unfold K;linarith only [a.kmin],a.ga,a.gb,
    a.width_sum,?_,?_,?_,?_,?_,?_⟩
  · linarith only [div_le_div_of_nonneg_right a.premium.le hp.le]
  · linarith only [div_le_div_of_nonneg_right (show A≤0.022 by linarith only [a.first_width]) a.jp.le]
  · linarith only [a.right_bound,hw]
  · intro;linarith only [hw]
  · intro hd hf
    exact a.low_armCost (by linarith only [hd]) hf
  intro hd
  linarith only [a.armCost (by linarith only [hd]) (.inl (by linarith only [hd])),a.high_plane]

lemma reverse (hs:j≤ i-z) :
    Side z (h+z) j (i-z) B A (j+h+z+A/j) (i+h+(B+z*(h+z))/(i-z)) := by
  have hp : 0< i-z := by linarith only [a.fmin]
  have hw := div_le_div_of_nonneg_right a.premium.le hp.le
  have hh : i-z-j<0.045 := by linarith only [a.difference_lower]
  refine ⟨a.zp,a.narrow,a.cp,a.upper,by linarith only [a.coarse,a.zp,a.midpoint],
    by linarith only [a.jmin],by linarith only [a.jmin,hs],
    by linarith only [a.left.2,hs],by linarith only [a.left.2],hs,
    by linarith only [hh],by unfold K;linarith only [a.kmin],a.gb,a.ga,
    by linarith only [a.width_sum],?_,?_,?_,?_,?_,?_⟩
  · linarith only [div_le_div_of_nonneg_right (show A≤0.022 by linarith only [a.first_width]) a.jp.le]
  · linarith only [hw]
  · field_simp
    linarith only [mul_le_mul_of_nonneg_right a.left.2.le hp.le,a.premium,a.jmin,hs]
  · intro h';linarith only [h',hh]
  · intro h';exfalso;linarith only [h',hh]
  intro h';linarith only [h',hh]

#print axioms forward
#print axioms reverse
end Given
end Colouring.Continuum.Residual.Localize
