module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 26 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test006_split0 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.x .leaf .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test006_split1 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test006_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x .leaf (.x .leaf .leaf)) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test006_split3 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.y .leaf (.x .leaf .leaf)) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test006_split4 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

theorem cert006 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) :=
  (joinY (joinW test006_split0 test006_split1) (joinY test006_split2 (joinW test006_split3 test006_split4)))
#print axioms cert006
end Colouring.Continuum.Residual.Localize.Joint
