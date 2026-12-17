module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 23 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test047_split0 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final)))))) (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))))))))), ?_⟩
  decide +kernel

theorem cert047 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  test047_split0

#print axioms cert047
end Colouring.Continuum.Residual.Support
