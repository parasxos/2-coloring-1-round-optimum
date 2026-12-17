module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 91 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test099_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.leaf .later) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))))))), ?_⟩
  decide +kernel

private theorem test099_split1 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test099_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .final) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))))) (.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test099_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

theorem cert099 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY test099_split0 (joinX (joinW test099_split1 test099_split2) test099_split3))

#print axioms cert099
end Colouring.Continuum.Residual.Support
