module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 22 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test023_split0 : Covered (BoxHi (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.y .leaf .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test023_split1 : Covered (BoxHi (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.x (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test023_split2 : Covered (BoxHi (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.y (.w (.w .leaf .leaf) .leaf) (.w (.w .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test023_split3 : Covered (BoxHi (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.y (.w (.y .leaf .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

theorem cert023 : Covered (BoxHi (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxHi (Box.span (-45/1000) (23/100))) (Box.span 0 (68/1000)) :=
  (joinY (joinY test023_split0 test023_split1) (joinY test023_split2 test023_split3))
#print axioms cert023
end Colouring.Continuum.Residual.Localize.Joint
