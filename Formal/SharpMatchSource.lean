module

public import SharpMatchNet
public import StrictMatchSource

@[expose] public section


/-! K05 and K09. The actual residual representative has the strict
width cap needed on all subsequent shells. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem source (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    Step.Source (residual g l) r := by
  have he:=parameters a b c
  have hw:=forward_scale a b c hp hr
  have hd : matchD g l< matchK g l :=
    he.difference_upper.trans (lt_trans (by norm_num) he.kmin)
  obtain ⟨hl,hu,_⟩:=scale_core a b c hp hr
  have h₀:=lt_of_mul_lt_mul_left ((hu.trans_lt hd).trans_eq hl.symm) hw.dp.le
  unfold Step.coreD Step.coreK at h₀
  refine ⟨pins_at a b c hp hr,by linarith only [h₀],⟨_,div_pos he.hp hw.dp,?_⟩,
    ⟨_,div_nonneg (mul_nonneg (d_pos a c).le (regime a b c).phase.pos.le)
      (sq_nonneg _),low_test a b c hr⟩⟩
  filter_upwards [(raw_low a b c hr).1] with x hx h'
  apply le_of_mul_le_mul_left _ hw.dp
  rw [mul_sub,hl,mul_div_cancel₀ _ hw.dp.ne']
  have hv:=hx h'
  unfold K at hv
  unfold matchK
  linarith only [hv]

#print axioms source
end Colouring.Continuum.Residual.Arms.Swap
