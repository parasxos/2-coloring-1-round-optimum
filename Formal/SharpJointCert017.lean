module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 56 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test017_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test017_split1 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test017_split2 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test017_split3 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test017_split4 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf (.x .leaf .leaf)) .leaf) (.w (.y .leaf (.x .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test017_split5 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test017_split6 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w .leaf .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test017_split7 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test017_split8 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test017_split9 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w .leaf .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

theorem cert017 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) :=
  (joinY (joinX (joinW test017_split0 test017_split1) (joinW test017_split2 test017_split3)) (joinY (joinW (joinW test017_split4 test017_split5) test017_split6) (joinW (joinX test017_split7 test017_split8) test017_split9)))
#print axioms cert017
end Colouring.Continuum.Residual.Localize.Joint
