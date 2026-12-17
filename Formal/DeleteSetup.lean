module

public import RemovalScore
public import TreeOrdered
public import Peaks

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Removal

def block (s : I) := Iic s ×ˢ Iic s
def separated (f : Rule) (s : I) :=
  Tree.both (event f) ∩ (Iic s ×ˢ Ioi s ×ˢ Ioi s ×ˢ Iic s)
def P₂ (f : Rule) (s : I) := volume.real (separated f s)
def payoff (f : Rule) (τ : ℝ) (p : I × I) :=
  τ*(Tree.incoming (event f) p + Tree.outgoing (event f) p)-
    Tree.incoming (event f) p * Tree.outgoing (event f) p -
    (∫ z, bits f (z,p.1,p.2)*Tree.incoming (event f) (z,p.1))-
    (∫ w, bits f (p.1,p.2,w)*Tree.outgoing (event f) (p.2,w))

end Colouring.Continuum.Removal
