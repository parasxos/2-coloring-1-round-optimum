module

public import SharpMatchSource

@[expose] public section


/-! K07. The capped-corner hypothesis follows directly from the
exchange inequality near zero and the separate width bound away from it. -/
noncomputable section
namespace Colouring.Continuum.Residual.Localize.Given
variable {N z h e κ H i j A B:ℝ}
lemma capped_area (a:Given N z h e κ H i j A B) (hb:B=0)
    (hu:(j+z-i)/(1-i-j)<0.30) :
    A≤(j+z-i)*(1-i-j-(j+z-i)) := by
  have hd:0<j+z-i:=by linarith only [a.match_gap hb,a.zp]
  rcases le_total (j+z-i) (h+z) with h'|h'
  · have h₀:0<axisConstant N z h e j := by linarith only [a.axis_pos]
    have h₁:=a.axis_ineq
    rw [hb] at h₁
    apply le_of_mul_le_mul_left _ a.cp
    linarith only [h₁,mul_nonneg a.zp.le (add_nonneg a.ga h₀.le),
      mul_nonneg (mul_nonneg hd.le a.cp.le) (sub_nonneg.mpr h')]
  have h₀:0<1-i-j:=by linarith only [a.kmin]
  have h₁:= (div_lt_iff₀ h₀).mp hu
  have hh : 0.078≤j+z-i := by linarith only [h',a.tall,a.zp]
  have hh':0.203≤1-i-j-(j+z-i):=by linarith only [h₁,a.kmin]
  exact a.first_width.le.trans (le_trans (by norm_num : (0.011:ℝ)≤0.078*0.203)
    (mul_le_mul hh hh' (by norm_num) hd.le))
end Colouring.Continuum.Residual.Localize.Given
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem area_core (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hu:matchD g l/matchK g l<0.30) :
    WeightedLayer.total (residual g l) ≤ Step.coreD (residual g l)*
      (Step.coreK (residual g l) r-Step.coreD (residual g l)) := by
  have hw:=forward_scale a b c hp hr
  have hb:=(match_inputs a b c hp hr (Lift.forward_only a b c hp hr).2.2.1).1
  have hs:=(parameters a b c).capped_area hb hu
  obtain ⟨hl,hd,_⟩:=scale_core a b c hp hr
  change costA g l≤ matchD g l*(matchK g l-matchD g l) at hs
  rw [←hw.area,←hd,←hl] at hs
  apply le_of_mul_le_mul_left _ (pow_pos hw.dp 2)
  linarith only [hs]

#print axioms area_core
end Colouring.Continuum.Residual.Arms.Swap
