module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 10 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test020_split0 : Covered (BoxLo (BoxHi (Box.span (29/100) (625/1000)))) (BoxLo (BoxLo (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) := by
  refine ⟨.leaf, ?_⟩
  decide +kernel

private theorem test020_split1 : Covered (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxHi (BoxLo (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) := by
  refine ⟨(.y .leaf (.w (.x .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test020_split2 : Covered (BoxHi (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxHi (BoxLo (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) := by
  refine ⟨(.x (.y .leaf (.w .leaf .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

theorem cert020 : Covered (BoxLo (BoxHi (Box.span (29/100) (625/1000)))) (BoxLo (Box.span (-45/1000) (23/100))) (Box.span 0 (68/1000)) :=
  (joinY test020_split0 (joinX test020_split1 test020_split2))
#print axioms cert020
end Colouring.Continuum.Residual.Localize.Joint
