module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 45 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test010_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test010_split1 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test010_split2 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w .leaf .leaf) (.y (.w .leaf .leaf) (.w .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem test010_split3 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test010_split4 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test010_split5 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test010_split6 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x .leaf .leaf) (.w .leaf (.x .leaf (.y .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem test010_split7 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test010_split8 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w .leaf (.w .leaf .leaf)) (.w .leaf (.w .leaf (.y .leaf .leaf)))), ?_⟩
  decide +kernel

theorem cert010 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) :=
  (joinY (joinW (joinW test010_split0 test010_split1) test010_split2) (joinW (joinW (joinY test010_split3 test010_split4) test010_split5) (joinY test010_split6 (joinW test010_split7 test010_split8))))
#print axioms cert010
end Colouring.Continuum.Residual.Localize.Joint
