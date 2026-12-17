module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 55 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test065_split0 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))))))), ?_⟩
  decide +kernel

private theorem test065_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)))) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test065_split2 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

theorem cert065 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY test065_split0 (joinX test065_split1 test065_split2))

#print axioms cert065
end Colouring.Continuum.Residual.Support
