module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 63 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test091_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))) (.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test091_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test091_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test091_split3 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test091_split4 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)), ?_⟩
  decide +kernel

private theorem test091_split5 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)), ?_⟩
  decide +kernel

private theorem test091_split6 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

theorem cert091 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW (joinY (joinX (joinW (joinY test091_split0 test091_split1) test091_split2) test091_split3) test091_split4) test091_split5) test091_split6)

#print axioms cert091
end Colouring.Continuum.Residual.Support
