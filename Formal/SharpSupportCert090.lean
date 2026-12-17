module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 101 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test090_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final)))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .final) (.leaf .final)))))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))))) (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test090_split1 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test090_split2 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .later) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test090_split3 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test090_split4 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

theorem cert090 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinW (joinY (joinX test090_split0 (joinW test090_split1 test090_split2)) test090_split3) test090_split4)

#print axioms cert090
end Colouring.Continuum.Residual.Support
