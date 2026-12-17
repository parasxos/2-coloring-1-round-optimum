module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 51 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test112_split0 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .infeasible))) (.y (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final)) (.y (.leaf .final) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .infeasible)))) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test112_split1 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test112_split2 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.leaf .infeasible), ?_⟩
  decide +kernel

private theorem test112_split3 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.leaf .infeasible), ?_⟩
  decide +kernel

private theorem test112_split4 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxHi (BoxHi (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

theorem cert112 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxHi (BoxLo (Box.span 0 1))) :=
  (joinW (joinY (joinX (joinW test112_split0 test112_split1) test112_split2) test112_split3) test112_split4)

#print axioms cert112
end Colouring.Continuum.Residual.Support
