module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 48 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test018_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test018_split1 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w (.x (.x .leaf .leaf) .leaf) .leaf) (.w (.w (.x .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test018_split2 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test018_split3 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test018_split4 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w (.x .leaf .leaf) .leaf) (.w (.x .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test018_split5 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test018_split6 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.w (.x .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test018_split7 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (BoxHi (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w .leaf .leaf) (.x (.w .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

theorem cert018 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (29/100) (625/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) :=
  (joinW (joinX (joinY test018_split0 (joinW test018_split1 test018_split2)) (joinY test018_split3 (joinW test018_split4 test018_split5))) (joinW test018_split6 test018_split7))
#print axioms cert018
end Colouring.Continuum.Residual.Localize.Joint
