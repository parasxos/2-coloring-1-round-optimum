module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 23 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test043_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))))) (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

theorem cert043 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (Box.span 0 1)))) :=
  test043_split0

#print axioms cert043
end Colouring.Continuum.Residual.Support
