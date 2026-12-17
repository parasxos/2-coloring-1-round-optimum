module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 5 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test000_split0 : Covered (BoxLo (BoxLo (Box.span (29/100) (625/1000)))) (BoxLo (Box.span (-45/1000) (23/100))) (Box.span 0 (68/1000)) := by
  refine ⟨(.y .leaf (.x (.x .leaf .leaf) (.w .leaf .leaf))), ?_⟩
  decide +kernel

theorem cert000 : Covered (BoxLo (BoxLo (Box.span (29/100) (625/1000)))) (BoxLo (Box.span (-45/1000) (23/100))) (Box.span 0 (68/1000)) :=
  test000_split0
#print axioms cert000
end Colouring.Continuum.Residual.Localize.Joint
