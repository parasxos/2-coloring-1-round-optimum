module

public import TreeSegmentSum
public import TreeSegmentCount

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large Hessian
open WeightedLayer (Guard Stable plateauRank plateauLength TerminalData)
open Collapse (Bounded bbits)
open Colouring.Tree (weight)
variable {f g h k : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)
variable {v w : I → ℝ} {τ:ℝ}

open WeightedLayer (data)
variable (d:Swap.Ready f r)
include d
theorem terminal_self (P:ℝ) :
    let k:=1-(r:ℝ)
    let v:=1-q f
    let b:=plateauLength (flipOuter f)
    let U:=q f*v-WeightedLayer.total f
    let p':=1-t f
    let W:=t f*p'-WeightedLayer.total (flipOuter f)
    ∀ᵐ p:Pair,plateauRank (flipOuter f)<p.1 → plateauRank (flipOuter f)<p.2 →
    self f r p=k*(v+b)-v*b-b^2-v^2-WeightedLayer.total f+k+3-U-W-b*(p'-b)+
      (data f r (plateauRank f) (plateauRank (flipOuter f)) P).G := by
  have he: (data f r (plateauRank f) (plateauRank (flipOuter f)) P).G =
      WeightedLayer.clip f (plateauRank f) -
        (q f-(r:ℝ)-plateauLength (flipOuter f))*(plateauCut f-q f) :=
    (data f r (plateauRank f) (plateauRank (flipOuter f)) (plateauLength f)).G_eq d.fit.low_layer
  have ht:=d.trace_sum
  simp only [aCut,bCut,d.closed,d.closed'] at ht
  dsimp only
  filter_upwards [d.hh_count] with v hv h₁ h₂
  rw [hv h₁ h₂,he,terminalCost]
  simp only [aCut,bCut,d.closed,d.closed',plateauLength]
  linarith only [ht]

theorem terminal_lower :
    let k:=1-(r:ℝ)
    let v:=1-q f
    let b:=plateauLength (flipOuter f)
    let U:=q f*v-WeightedLayer.total f
    let p':=1-t f
    let W:=t f*p'-WeightedLayer.total (flipOuter f)
    ∀ᵐ p:Pair,plateauRank (flipOuter f)<p.1 → plateauRank (flipOuter f)<p.2 →
    k*(v+b)-v*b-b^2-v^2-WeightedLayer.total f+k+3-U-W-b*(p'-b) ≤ self f r p := by
  filter_upwards [terminal_self d 0] with v hv h₁ h₂
  exact le_add_of_nonneg_right (d.g_nonnegative 0) |>.trans_eq (hv h₁ h₂).symm

#print axioms terminal_self
#print axioms terminal_lower

end Colouring.Continuum.Residual.Arms.Lift
