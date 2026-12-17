module

public import TreeWeightedPairLine
public import StrictCornerPrice

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian WeightedLayer
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)

open PairStep
variable {U V S : Set I}

set_option maxHeartbeats 600000 in
lemma line_test (hq:lowerCut g<σ l) (hU:MeasurableSet U) (hS:MeasurableSet S)
    {H:I→Bool} {F X R:I→ℝ} {w d:ℝ} (hh:Measurable H) (hF:Bounded F) (hX:Bounded X) (hR:Bounded R)
    (he : ∀ᵐ x:I,1-bit (H (ι g l x))=X x)
    (hp : ∀ᵐ x:I,F (ι g l x) = -Strip.L g l*(1-(r:ℝ)-d-R x) ∨
      F (ι g l x) ≤ -Strip.L g l*(1-(r:ℝ)-d-R x) ∧ X x ≤ U.indicator (1:I→ℝ) x)
    (hw : ∀ᵐ z:I,z∈S → z∉J g l ∧ H z≠true ∧ F z=w) :
    (∫ z,bit (side g l (·∈U) S z (H z))-bit (H z)) =
        Strip.L g l*((∫ x,X x)-volume.real U)+volume.real S ∧
    Strip.L g l^2*((1-(r:ℝ)-d)*(volume.real U-(∫ x,X x))-(∫ x in U,R x)+(∫ x,X x*R x))+
      volume.real S*w ≤ (∫ z,F z*(bit (side g l (·∈U) S z (H z))-bit (H z))) := by
  constructor
  · have hh := line_change hq hU hS hh (Bounded.const 1) hX he
      (v:=1) (hw.mono fun _ hz h => ⟨(hz h).1,(hz h).2.1,rfl⟩)
    simp only [one_mul,mul_one] at hh
    rw [hh,integral_sub hX.int (Bounded.one.indicator hU).int,integral_indicator_one hU]
  rw [line_change hq hU hS hh hF hX he hw, sq,mul_assoc]
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (show 0≤Strip.L g l from sub_nonneg.mpr hq.le)) _
  let Y:=U.indicator (1:I→ℝ)
  have by' : Bounded Y := Bounded.one.indicator hU
  have iv : (∫ x,Y x*R x)=(∫ x in U,R x) := by
    rw [← integral_indicator hU];apply integral_congr_ae; filter_upwards with x; by_cases h:x∈U <;>simp [Y,indicator,h]
  rw [←iv,show volume.real U=(∫ x,Y x) from (integral_indicator_one hU).symm,
    ←integral_sub by'.int hX.int,←integral_const_mul,
    ←integral_sub ((by'.sub hX).int.const_mul _) (by'.mul hR).int]
  erw [
    ←integral_add ((((by'.sub hX).int.const_mul _).sub (by'.mul hR).int)) (hX.mul hR).int,
    ←integral_const_mul]
  refine integral_mono_ae (((((by'.sub hX).int.const_mul _).sub (by'.mul hR).int).add
    (hX.mul hR).int).const_mul _) ((hF.comp (ι_meas hq)).mul (hX.sub by')).int ?_
  filter_upwards [hp] with x hx
  calc
    _ = -Strip.L g l*(1-(r:ℝ)-d-R x)*(X x-Y x) := by simp only [Pi.sub_apply];ring
    _ ≤ _ := hx.elim (fun h => by rw [h]) fun h =>
        mul_le_mul_of_nonpos_right h.1 (sub_nonpos.mpr h.2)

#print axioms line_test
end Colouring.Continuum.Residual.Arms.Swap
