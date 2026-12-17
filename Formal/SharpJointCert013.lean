module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 55 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test013_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf (.x .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test013_split1 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test013_split2 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test013_split3 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test013_split4 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf (.x .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test013_split5 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test013_split6 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w .leaf .leaf) (.w .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test013_split7 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test013_split8 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test013_split9 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test013_split10 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w .leaf .leaf) (.x (.y .leaf .leaf) (.w .leaf .leaf))), ?_⟩
  decide +kernel

theorem cert013 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) :=
  (joinY (joinY (joinW test013_split0 test013_split1) (joinW test013_split2 test013_split3)) (joinY (joinW (joinW test013_split4 test013_split5) test013_split6) (joinW (joinW (joinX test013_split7 test013_split8) test013_split9) test013_split10)))
#print axioms cert013
end Colouring.Continuum.Residual.Localize.Joint
