module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 99 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test003_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.y .leaf .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test003_split1 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.y .leaf (.x .leaf .leaf)) .leaf) (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split2 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.y .leaf .leaf) .leaf) (.w (.x .leaf (.y .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test003_split3 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test003_split4 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x (.x .leaf .leaf) (.y .leaf .leaf)) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split5 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x .leaf (.y .leaf .leaf)) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split6 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split7 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.y .leaf (.x .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test003_split8 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.y (.x .leaf .leaf) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test003_split9 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test003_split10 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x .leaf (.y .leaf .leaf)) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split11 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.y .leaf (.x .leaf .leaf)) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test003_split12 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split13 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split14 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split15 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x .leaf (.x .leaf .leaf)) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test003_split16 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x (.x .leaf .leaf) (.x .leaf .leaf)) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test003_split17 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w .leaf .leaf) (.w .leaf (.w .leaf .leaf))), ?_⟩
  decide +kernel

theorem cert003 : Covered (BoxHi (BoxLo (BoxLo (Box.span (29/100) (625/1000))))) (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) :=
  (joinX (joinY (joinY test003_split0 test003_split1) (joinY (joinW test003_split2 test003_split3) (joinY test003_split4 test003_split5))) (joinY (joinY test003_split6 (joinW (joinX test003_split7 test003_split8) test003_split9)) (joinY (joinY test003_split10 (joinW test003_split11 test003_split12)) (joinY (joinX test003_split13 test003_split14) (joinW (joinY test003_split15 test003_split16) test003_split17)))))
#print axioms cert003
end Colouring.Continuum.Residual.Localize.Joint
