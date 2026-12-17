module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 33 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test005_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.x .leaf (.x .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test005_split1 : Covered (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x .leaf (.x .leaf .leaf)) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test005_split2 : Covered (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.x (.w (.x .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test005_split3 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.y .leaf (.x .leaf .leaf)) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test005_split4 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf (.x .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test005_split5 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

theorem cert005 : Covered (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) :=
  (joinY (joinY test005_split0 test005_split1) (joinY test005_split2 (joinX test005_split3 (joinW test005_split4 test005_split5))))
#print axioms cert005
end Colouring.Continuum.Residual.Localize.Joint
