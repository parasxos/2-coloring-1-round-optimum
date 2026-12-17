module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 78 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test015_split0 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split1 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w .leaf (.w .leaf (.x .leaf .leaf))) (.w .leaf (.w .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem test015_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split3 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test015_split4 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w .leaf (.w .leaf (.x .leaf .leaf))) (.w .leaf (.w .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test015_split5 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split6 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split7 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (BoxHi (Box.span 0 (68/1000))))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split8 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (BoxHi (Box.span 0 (68/1000))))) := by
  refine ⟨(.x (.x (.w .leaf (.y .leaf .leaf)) (.w .leaf .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split9 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split10 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test015_split11 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf (.w .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test015_split12 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) (.w (.x .leaf .leaf) (.w .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test015_split13 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.w .leaf (.x .leaf .leaf)) (.x (.w .leaf .leaf) (.w .leaf .leaf))), ?_⟩
  decide +kernel

theorem cert015 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) :=
  (joinY (joinY (joinW test015_split0 test015_split1) (joinW test015_split2 (joinW test015_split3 test015_split4))) (joinY (joinW test015_split5 (joinW test015_split6 (joinW test015_split7 test015_split8))) (joinW test015_split9 (joinW test015_split10 (joinX (joinY test015_split11 test015_split12) test015_split13)))))
#print axioms cert015
end Colouring.Continuum.Residual.Localize.Joint
