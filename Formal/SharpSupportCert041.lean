module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 24 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test041_split0 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final))))))))), ?_⟩
  decide +kernel

theorem cert041 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) :=
  test041_split0

#print axioms cert041
end Colouring.Continuum.Residual.Support
