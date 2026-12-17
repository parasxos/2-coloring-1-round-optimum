module

public import StrictEulerWeights

@[expose] public section


/-! R10. The combined Euler budget in the original coordinates and on the unrestricted optimizer. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


include a b c
theorem budget {S:ℝ} (hs:S*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hα:height g l+Large.gap g ≤ α g l) {R:I→ℝ} (hb:Bounded R) (hr:AntitoneOn R (J g l))
    (hp:∀ᵐ y:I,y∈H g l (β g l) → R y∈Icc 0 (leftCost g l y)) :
    0≤E g l ∧ 0≤avg g l R ∧
    (α g l-height g l)*β g l*avg g l R +
      Euler.rawD (u g) (Large.gap g) (height g l) (α g l) (β g l) S*E g l ≤
      Euler.rawW (u g) (Large.gap g) (height g l) (α g l) (β g l) S := by
  refine ⟨E_pos a c,div_nonneg (integral_nonneg_of_ae ?_) (h_pos a c).le,?_⟩
  · rw [EventuallyLE,ae_restrict_iff' (H_meas _ _ _)]
    filter_upwards [hp] with y hy hx
    exact (hy (H_sub c.right.le hx)).1
  change i₀ g l*β g l*avg g l R+(K₀ g l-U₀ g l S-ε g l)*E g l ≤ W₀ g l S
  linarith only [weight_left a b c hs hα hb hr hp,weight_right a b c,fund a b c hs hα]

#print axioms budget


end Colouring.Continuum.Residual.Arms
