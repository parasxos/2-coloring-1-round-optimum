module

public import SharpChildFrame
public import TreeWeightedTests
public import SharpChildTestPoints

@[expose] public section


/-! W10. Orient the actual projected lengths by the larger projection
excess. The shell on the maximizing parent is used exactly once. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem project_stems (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l)
    (hn:volume (Action.hiC (residual g l))≠0)
    (hj:Stem (residual g l) r) (hk:Stem (flipOuter (residual g l)) r) :
    Projected f g h l := by
  have ht := transport_at a b c hp hr
  have hw₁ := upper_start ht.meas ht.alt ht.response hp ht.pin
  have hw₂ := upper_start (flipOuter_meas ht.meas) (flipOuter_alt ht.alt)
    ht.response.flip hp ht.pin'
  have hu : 0 ≤ WeightedLayer.excess (residual g l) r :=
    nonneg_of_mul_nonneg_right ht.nonneg (pow_pos ht.apos 3)
  have hv : 0 ≤ WeightedLayer.excess (flipOuter (residual g l)) r := by
    rwa [excess_flip ht.alt]
  obtain ⟨hl,hh⟩ := width_caps a b c
  exact project_from a b c hp hr hn hj hk
    (edge_tests ht.meas ht.alt ht.response hj hk hn hw₁ hw₂ hu hl)
    (edge_tests (flipOuter_meas ht.meas) (flipOuter_alt ht.alt)
      ht.response.flip hk hj (flip_plateau_pos hn) hw₂ hw₁ hv hh)

#print axioms project_stems
end Colouring.Continuum.Residual.Arms.Swap
