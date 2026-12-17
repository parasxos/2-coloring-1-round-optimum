module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 90 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test098_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .later)) (.leaf .final)))))))), ?_⟩
  decide +kernel

private theorem test098_split1 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .later)))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.leaf .later) (.leaf .final)))))) (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .later) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test098_split2 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.leaf .later) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test098_split3 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))) (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test098_split4 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .infeasible)))), ?_⟩
  decide +kernel

theorem cert098 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY (joinX test098_split0 test098_split1) (joinX (joinW test098_split2 test098_split3) test098_split4))

#print axioms cert098
end Colouring.Continuum.Residual.Support
