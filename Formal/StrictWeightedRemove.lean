module

public import StrictWeightedBound
public import StrictWeightedIdentity

@[expose] public section


/-! W07. The price equals the exact mass remaining after deletion. -/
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

variable (d:Regime g h l)
include a b c d
theorem deletion_of
    (ha : ∀ᵐ x:I,x∈initial g l → action g h l x =
      price g*Strip.L g l^2+u g*bCut f*(Large.gap g-bCut f)-Large.gap g*(U g l-height g l*β g l)) :
    unweighted g h l-cRank g l*(price g*Strip.L g l^2+u g*bCut f*(Large.gap g-bCut f)-
      Large.gap g*(U g l-height g l*β g l))+
      cRank g l^2*(price g*(rows g l+cols g l)-rows g l*cols g l) ≤ ((3+Sharp.κ₀)/8)*price g^4 := by
  have he := smaller_bound a c d
  have hc : volume.real (initial g l)=cRank g l := H_mass d.phase.pos.le d.phase.size
  rw [smaller_value a b c d,setIntegral_congr_ae (H_meas ..) ha,setIntegral_const,smul_eq_mul,hc] at he
  exact he

#print axioms deletion_of


end Colouring.Continuum.Residual.Arms
