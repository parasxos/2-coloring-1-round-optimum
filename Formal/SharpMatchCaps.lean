module

public import SharpJointFinal

@[expose] public section


/-! The two low-axis caps in unit ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem rise_caps (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) :
    (∀ᵐ x:I,x<lowerCut (residual g l) → WeightedLayer.rise (residual g l) x≤
      1+(r:ℝ)-q (residual g l)-t (residual g l)) ∧
    (∀ᵐ x:I,x<lowerCut (flipOuter (residual g l)) → WeightedLayer.rise (flipOuter (residual g l)) x≤
      1+(r:ℝ)-t (residual g l)-q (residual g l)) := by
  have hw:=forward_scale a b c hp hr
  have hk:=hw.width
  have he:=parameters a b c
  obtain ⟨hl,hu⟩:=raw_low a b c hr
  constructor
  · filter_upwards [hl] with x hx hy
    apply le_of_mul_le_mul_left _ hw.dp
    have h₁:=hx hy
    unfold K at h₁
    linarith only [hk,h₁,he.hp]
  filter_upwards [hu] with x hx hy
  apply le_of_mul_le_mul_left _ hw.dp
  have h₁:=hx hy
  unfold K at h₁
  linarith only [hk,h₁,div_pos (mul_pos he.hp he.jp) (add_pos he.jp he.zp)]

#print axioms rise_caps
end Colouring.Continuum.Residual.Arms.Swap
