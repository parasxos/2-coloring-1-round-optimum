module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 51 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test012_split0 : Covered (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x .leaf .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test012_split1 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x .leaf .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test012_split2 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.y .leaf .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test012_split3 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.y .leaf (.x .leaf .leaf)) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test012_split4 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.y .leaf (.x .leaf .leaf)) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test012_split5 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test012_split6 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test012_split7 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test012_split8 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

theorem cert012 : Covered (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))) (BoxLo (BoxHi (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) :=
  (joinY (joinY test012_split0 (joinX test012_split1 test012_split2)) (joinX (joinY test012_split3 (joinW test012_split4 test012_split5)) (joinY test012_split6 (joinW test012_split7 test012_split8))))
#print axioms cert012
end Colouring.Continuum.Residual.Localize.Joint
