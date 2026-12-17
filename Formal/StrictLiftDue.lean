module

public import StrictLiftAmounts

@[expose] public section


/-! W11–W18. Match each actual terminal coefficient with the six-endpoint estimate in the original coordinates. -/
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

open Hessian (Law uniform)
open WeightedLayer (selected plateauLength plateauRank)
variable {ρ ν θ ω:I→ℝ} {S H:Set I} {V:Pair→ℝ} {F:I→ℝ} {A B C P τ ε η:ℝ}

lemma slot_scale {u z a:ℝ} (hu:0<u) :
    (1/u-1-z/u)/2-(a-u)/u=slot (1/u) u z a/u := by
  unfold slot
  field_simp

set_option maxHeartbeats 600000 in
lemma coefficient_scaled {u z a e q t b A K:ℝ} (hu:0<u) (hL:0<slot (1/u) u z a)
    (hk:0<K) (he:K=a+(a-u+z)-q-t) :
    topCost (1/u) u z a e q t b A (Cubic.Q (1/u) (z/u) (e/u)) =
      u^2*Localize.coeff (1/u) (z/u) ((a-u)/u) (e/u) (K/u) ((q-b-A/K)/u) := by
  unfold Localize.coeff Localize.adjustment topCost
  dsimp only
  rw [←he,slot_scale hu]
  field_simp
  ring

include a b c
theorem due_forward (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (x:ℝ) :
    due f g (residual g l) l x=
      pen f g l (β g l-Strip.L g l*x-A₀ g l/K₀ g l) := by
  rw [due,(Swap.cuts a b c (regime a b c)).1,(Swap.cuts a b c (regime a b c)).2,
    ←(areas_at a b c hp hr).1]
  have he:K₀ g l=Strip.L g l+(Strip.L g l-u g+Large.gap g)-β g l-α g l := by
    rw [height_id];unfold K₀ Euler.rawK;ring
  rw [quota,coefficient_scaled (upos a.term.sel) (slot_pos a c) (K_pos a c) he,
    show Strip.L g l-u g=height g l from by rw [height_id];ring]
  rfl

theorem due_reverse (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (x:ℝ) :
    due f g (flipOuter (residual g l)) l x=
      pen f g l (α g l-Strip.L g l*x-B₀ g l/K₀ g l) := by
  rw [due,show q (flipOuter (residual g l))=t (residual g l) from rfl,
    show t (flipOuter (residual g l))=q (residual g l) from rfl,
    (Swap.cuts a b c (regime a b c)).1,(Swap.cuts a b c (regime a b c)).2,
    ←(areas_at a b c hp hr).2]
  have he:K₀ g l=Strip.L g l+(Strip.L g l-u g+Large.gap g)-α g l-β g l := by
    rw [height_id];unfold K₀ Euler.rawK;ring
  rw [quota,coefficient_scaled (upos a.term.sel) (slot_pos a c) (K_pos a c) he,
    show Strip.L g l-u g=height g l from by rw [height_id];ring]
  rfl

#print axioms due_forward
#print axioms due_reverse

end Colouring.Continuum.Residual.Arms.Lift
