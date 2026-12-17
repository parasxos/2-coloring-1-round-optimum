module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 60 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test019_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split1 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x (.x .leaf .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split2 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.w .leaf .leaf) (.w .leaf .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split3 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w (.x .leaf .leaf) .leaf) (.w (.x .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test019_split4 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test019_split5 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.y .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test019_split6 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x (.x .leaf .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split7 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.y .leaf .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split8 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x .leaf .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split9 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x .leaf .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split10 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test019_split11 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.w .leaf .leaf) .leaf), ?_⟩
  decide +kernel

theorem cert019 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) :=
  (joinY (joinX (joinW (joinY test019_split0 test019_split1) test019_split2) (joinW (joinW test019_split3 test019_split4) test019_split5)) (joinW (joinX (joinY test019_split6 test019_split7) (joinY test019_split8 test019_split9)) (joinW test019_split10 test019_split11)))
#print axioms cert019
end Colouring.Continuum.Residual.Localize.Joint
