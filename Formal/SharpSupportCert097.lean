module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 94 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test097_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test097_split1 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test097_split2 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test097_split3 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test097_split4 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

theorem cert097 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinW (joinY (joinX (joinW test097_split0 test097_split1) test097_split2) test097_split3) test097_split4)

#print axioms cert097
end Colouring.Continuum.Residual.Support
