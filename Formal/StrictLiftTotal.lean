module

public import StrictLiftPolynomial

@[expose] public section


/-! W11–W18. Parent value as the true residual value plus an explicit weighted polynomial. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

include a b c
theorem total (hv:Bounded v) {θ U:ℝ} (ht:∀ᵐ x:I,σ l<x→v x=θ)
    (hu:mass v univ=(1/u g)*U)
    (hk:mass v (core g)-mass v (low g)=U+mass v (Strip.band g))
    (hl:(l:ℝ)*θ=((1/u g)*U-U-mass v (Strip.band g))/2-(mass v (J g l)-U)) :
    (∫ p,Tree.power₄ v p*Tree.payoff 1 (event h) p) =
      value v (J g l) (missing h) (U-mass v (Strip.band g))+
      base (1/u g) U (mass v (Strip.band g)) (mass v (J g l)) (bCut f*θ)
        (mass v (leftSet g l)) (box v (J g l) (J g l) (incomingTrace g l))
        (Cubic.Q (1/u g) (Large.gap g/u g) (bCut f/u g)) := by
  let d:=regime a b c
  have he:=prefix_total a b c hv ht U
  dsimp only at he
  rw [budget_def hv c.blocks.meas,lower_identity a b c hv,hk,he,
    mass_add hv measurableSet_Ioo (pieces g l) (breadth_split a c),
    value,mean_move a b c hv d,joint_move a b c hv d,hu,optimal_score a c,value]
  have hw : (1/u g)*U=mass v (low g)+mass v (core g) := hu.symm.trans (mass_rank hv _)
  exact parent_algebra (by linarith only [hk,hw]) (by linarith only [hw,hk]) hl (coefficient a b c)

#print axioms total

end Colouring.Continuum.Residual.Arms.Lift
