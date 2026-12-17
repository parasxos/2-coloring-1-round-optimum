module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 121 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test066_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test066_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .later)) (.leaf .final)))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test066_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test066_split3 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .final) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test066_split4 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test066_split5 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

theorem cert066 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY (joinX (joinW test066_split0 (joinY test066_split1 test066_split2)) (joinW test066_split3 test066_split4)) test066_split5)

#print axioms cert066
end Colouring.Continuum.Residual.Support
