module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 36 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test093_split0 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.y (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test093_split1 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test093_split2 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.leaf .infeasible) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test093_split3 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test093_split4 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.leaf .infeasible), ?_⟩
  decide +kernel

theorem cert093 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (Box.span 0 1)))) :=
  (joinW (joinY (joinX (joinW test093_split0 test093_split1) test093_split2) test093_split3) test093_split4)

#print axioms cert093
end Colouring.Continuum.Residual.Support
