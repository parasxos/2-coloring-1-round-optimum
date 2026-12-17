module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 66 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test011_split0 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.w (.x .leaf .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test011_split1 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test011_split2 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test011_split3 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test011_split4 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w .leaf (.x .leaf .leaf)) (.w .leaf (.w .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem test011_split5 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test011_split6 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test011_split7 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf (.y .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test011_split8 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf (.w .leaf (.y .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem test011_split9 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test011_split10 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test011_split11 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (BoxHi (BoxHi (Box.span 0 (68/1000))))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test011_split12 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (BoxHi (Box.span 0 (68/1000))))) := by
  refine ⟨(.y (.w .leaf .leaf) (.w .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test011_split13 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxHi (BoxHi (BoxHi (Box.span 0 (68/1000))))) := by
  refine ⟨(.y (.w .leaf (.x .leaf (.x .leaf .leaf))) (.w .leaf (.w .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

theorem cert011 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) :=
  (joinY (joinW (joinW (joinY test011_split0 test011_split1) test011_split2) (joinW test011_split3 test011_split4)) (joinY (joinW test011_split5 (joinW test011_split6 (joinX test011_split7 test011_split8))) (joinW test011_split9 (joinW test011_split10 (joinW test011_split11 (joinX test011_split12 test011_split13))))))
#print axioms cert011
end Colouring.Continuum.Residual.Localize.Joint
