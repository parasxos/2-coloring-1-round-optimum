module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 85 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test016_split0 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w (.x .leaf .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test016_split1 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test016_split2 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.y .leaf .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test016_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test016_split4 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test016_split5 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w .leaf (.x .leaf .leaf)) (.y (.w .leaf .leaf) (.w .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test016_split6 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test016_split7 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test016_split8 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w .leaf .leaf) (.w .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test016_split9 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.w .leaf .leaf) (.y .leaf .leaf)) (.w (.x .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test016_split10 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) (.x .leaf .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test016_split11 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w .leaf (.x .leaf .leaf)) (.w (.w .leaf .leaf) (.w .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test016_split12 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) (.x .leaf .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test016_split13 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w .leaf .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test016_split14 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

theorem cert016 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) :=
  (joinY (joinY (joinW (joinW test016_split0 test016_split1) test016_split2) (joinW (joinW test016_split3 test016_split4) test016_split5)) (joinY (joinW (joinY test016_split6 test016_split7) (joinW test016_split8 test016_split9)) (joinY (joinW test016_split10 test016_split11) (joinW test016_split12 (joinW test016_split13 test016_split14)))))
#print axioms cert016
end Colouring.Continuum.Residual.Localize.Joint
