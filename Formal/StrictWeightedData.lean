module

public import TreeSwapData
public import StrictHingeFinal

@[expose] public section


/-! W07. Directed score of the complemented rule on measurable subintervals. -/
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

def rawMass (g h:Rule) (l:I) := ∫ v in J g l ×ˢ J g l ×ˢ J g l,1-bits h v

def overlapMass (g h:Rule) (l:I) :=
  ∫ v in J g l ×ˢ J g l,missingIn g h l v * missingOut g h l v
def unweighted (g h:Rule) (l:I) := price g*rawMass g h l - overlapMass g h l

abbrev breadth (g:Rule) (l:I) := Ioo (small g) (σ l)
def paidPrior (h:Rule) (S:Set I) (v:Pair) := ∫ z in S,1-bits h (z,v)
def paidAfter (h:Rule) (S:Set I) (v:Pair) := ∫ z in S,1-bits h (v.1,v.2,z)
def upperMass (h:Rule) (S:Set I) := ∫ v in S ×ˢ S ×ˢ S,1-bits h v
def collision (h:Rule) (S:Set I) := ∫ v in S ×ˢ S,paidPrior h S v * paidAfter h S v
def value (h:Rule) (S:Set I) (p:ℝ) := p*upperMass h S-collision h S


end Colouring.Continuum.Residual.Arms
