module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 11 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test024_split0 : Covered (BoxHi (BoxHi (Box.span (29/100) (625/1000)))) (BoxLo (Box.span (-45/1000) (23/100))) (Box.span 0 (68/1000)) := by
  refine ⟨(.x (.w (.x .leaf .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test024_split1 : Covered (BoxHi (BoxHi (Box.span (29/100) (625/1000)))) (BoxHi (Box.span (-45/1000) (23/100))) (Box.span 0 (68/1000)) := by
  refine ⟨(.y (.x (.w (.y .leaf .leaf) .leaf) (.x .leaf .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

theorem cert024 : Covered (BoxHi (BoxHi (Box.span (29/100) (625/1000)))) (Box.span (-45/1000) (23/100)) (Box.span 0 (68/1000)) :=
  (joinY test024_split0 test024_split1)
#print axioms cert024
end Colouring.Continuum.Residual.Localize.Joint
