module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 95 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test007_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test007_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test007_split2 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test007_split3 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test007_split4 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test007_split5 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.y .leaf .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test007_split6 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.y .leaf (.x .leaf .leaf)) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test007_split7 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test007_split8 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test007_split9 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test007_split10 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x .leaf .leaf) (.w .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test007_split11 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test007_split12 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.y .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test007_split13 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.w (.x .leaf .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test007_split14 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test007_split15 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test007_split16 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.y .leaf .leaf) (.w .leaf (.y .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test007_split17 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test007_split18 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w .leaf (.y .leaf .leaf)) (.w .leaf (.y .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

theorem cert007 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) :=
  (joinY (joinX (joinY test007_split0 test007_split1) (joinY test007_split2 (joinW test007_split3 test007_split4))) (joinY (joinX (joinW (joinX test007_split5 test007_split6) test007_split7) (joinW (joinY test007_split8 test007_split9) test007_split10)) (joinW (joinY (joinX test007_split11 test007_split12) (joinW (joinX test007_split13 test007_split14) test007_split15)) (joinX test007_split16 (joinW test007_split17 test007_split18)))))
#print axioms cert007
end Colouring.Continuum.Residual.Localize.Joint
