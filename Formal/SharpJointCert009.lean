module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 53 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test009_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test009_split1 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf (.x .leaf .leaf)) .leaf)), ?_⟩
  decide +kernel

private theorem test009_split2 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test009_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w .leaf .leaf) (.x (.x .leaf .leaf) (.w .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test009_split4 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x .leaf (.x .leaf .leaf)) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test009_split5 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) .leaf) (.w .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

private theorem test009_split6 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test009_split7 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test009_split8 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.y .leaf .leaf) (.w .leaf (.x .leaf (.y .leaf .leaf)))), ?_⟩
  decide +kernel

theorem cert009 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) :=
  (joinY (joinW (joinW (joinX test009_split0 test009_split1) test009_split2) test009_split3) (joinX (joinY test009_split4 test009_split5) (joinW (joinW test009_split6 test009_split7) test009_split8)))
#print axioms cert009
end Colouring.Continuum.Residual.Localize.Joint
