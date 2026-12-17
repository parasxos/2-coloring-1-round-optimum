module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 41 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test008_split0 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.w (.x .leaf .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test008_split1 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x (.y .leaf .leaf) (.y .leaf (.x .leaf .leaf))) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test008_split2 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w (.w (.y .leaf .leaf) .leaf) .leaf) (.w (.w (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test008_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test008_split4 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.y .leaf (.x .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test008_split5 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test008_split6 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test008_split7 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.x (.w .leaf .leaf) (.w .leaf (.x .leaf .leaf))), ?_⟩
  decide +kernel

theorem cert008 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (Box.span 0 (68/1000)) :=
  (joinY (joinY test008_split0 test008_split1) (joinY (joinW test008_split2 test008_split3) (joinW (joinW (joinX test008_split4 test008_split5) test008_split6) test008_split7)))
#print axioms cert008
end Colouring.Continuum.Residual.Localize.Joint
