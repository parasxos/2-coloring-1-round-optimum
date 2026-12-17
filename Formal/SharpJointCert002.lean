module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 19 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test002_split0 : Covered (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf (.x .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test002_split1 : Covered (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x .leaf .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test002_split2 : Covered (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

theorem cert002 : Covered (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) :=
  (joinY test002_split0 (joinY test002_split1 test002_split2))
#print axioms cert002
end Colouring.Continuum.Residual.Localize.Joint
