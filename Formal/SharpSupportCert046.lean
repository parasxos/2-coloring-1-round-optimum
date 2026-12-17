module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 19 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test046_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))))) (.y (.x (.leaf .early) (.leaf .later)) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.leaf .later) (.leaf .final))))) (.y (.leaf .later) (.leaf .later)))))), ?_⟩
  decide +kernel

theorem cert046 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (Box.span 0 1)))) :=
  test046_split0

#print axioms cert046
end Colouring.Continuum.Residual.Support
