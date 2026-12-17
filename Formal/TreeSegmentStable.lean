module

public import TreeSegmentSlots

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I} {δ Q:ℝ}


def Guard (f k:Rule) := ∀ᵐ v:T,
    (inDeg f v.2:ℝ)=1 ∨ (outDeg f (v.1,v.2.1):ℝ)=1 → k v=true

def value (f:Rule) (r:I) := (1-(r:ℝ))*Tree.M (event f)-Tree.J (event f)

structure Stable (f:Rule) (r:I) : Prop where
  best : ∀ k:Rule, Measurable k → Guard f k → value k r ≤ value f r
  tie : ∀ k:Rule, Measurable k → Guard f k → value k r=value f r →
    Tree.M (event k)=Tree.M (event f)
  station : ∀ k:Rule, Measurable k → Alternating k → Guard f k → value k r=value f r →
    Tree.actionScore (1-(r:ℝ)) k (Tree.top k) = Tree.actionScore (1-(r:ℝ)) f (Tree.top f)
  strict : ∀ k:Rule, Measurable k → Guard f k → value k r=value f r →
    ∀ᵐ v:T, (inDeg f v.2:ℝ)≠1 → (outDeg f (v.1,v.2.1):ℝ)≠1 →
      (k v=true ↔ incident k v<1-(r:ℝ)) ∧ incident k v≠1-(r:ℝ)

end Colouring.Continuum.WeightedLayer
