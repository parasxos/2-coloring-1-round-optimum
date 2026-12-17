module

public import TreeTopActions
public import SharpProjectionCut

@[expose] public section


/-! W10. The insertion trial after complementing the upper cube.
All entries outside the two upper spectator ranks remain fixed. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open Tree

def testTop (p : Tree.Actions) (w:I) : Tree.Actions :=
  ⟨fun x y => if w<x ∧ w<y then true else p.L x y,
   fun x y => if w<x ∧ w<y then false else p.C x y,
   fun x y => if w<x ∧ w<y then true else p.R x y⟩

end Colouring.Continuum.WeightedLayer
