module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 167 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test104_split0 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .later) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test104_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test104_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)))) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.leaf .final) (.leaf .final)))) (.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .later) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test104_split3 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test104_split4 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))))) (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final)))) (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test104_split5 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test104_split6 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test104_split7 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test104_split8 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test104_split9 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .infeasible)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test104_split10 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

theorem cert104 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (Box.span 0 1)))) :=
  (joinW (joinY (joinX (joinW (joinY test104_split0 (joinX (joinW test104_split1 test104_split2) test104_split3)) (joinY (joinX (joinW test104_split4 test104_split5) test104_split6) test104_split7)) test104_split8) test104_split9) test104_split10)

#print axioms cert104
end Colouring.Continuum.Residual.Support
