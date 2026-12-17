module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 34 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test001_split0 : Covered (BoxLo (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.y .leaf (.y .leaf .leaf)) (.y (.x .leaf .leaf) (.y .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem test001_split1 : Covered (BoxLo (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.x .leaf (.y .leaf .leaf)) (.w (.x .leaf (.x .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test001_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.y .leaf .leaf) (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test001_split3 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) (.w (.y .leaf .leaf) .leaf))), ?_⟩
  decide +kernel

private theorem test001_split4 : Covered (BoxLo (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxHi (Box.span (-45/1000) (23/100))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.x .leaf (.y (.y .leaf .leaf) (.w (.y .leaf (.y .leaf .leaf)) .leaf))), ?_⟩
  decide +kernel

theorem cert001 : Covered (BoxLo (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxHi (Box.span (-45/1000) (23/100))) (Box.span 0 (68/1000)) :=
  (joinW (joinY test001_split0 (joinY test001_split1 (joinX test001_split2 test001_split3))) test001_split4)
#print axioms cert001
end Colouring.Continuum.Residual.Localize.Joint
