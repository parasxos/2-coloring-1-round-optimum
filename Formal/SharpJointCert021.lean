module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 35 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test021_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.y (.w (.w .leaf .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test021_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test021_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test021_split3 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test021_split4 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.y .leaf .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test021_split5 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

theorem cert021 : Covered (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) :=
  (joinX (joinY test021_split0 (joinY test021_split1 (joinW test021_split2 test021_split3))) (joinY test021_split4 test021_split5))
#print axioms cert021
end Colouring.Continuum.Residual.Localize.Joint
