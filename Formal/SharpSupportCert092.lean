module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 47 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test092_split0 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))))) (.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.y (.x (.w (.leaf .final) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)))) (.w (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test092_split1 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test092_split2 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.w (.leaf .final) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test092_split3 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

theorem cert092 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY (joinX (joinW test092_split0 test092_split1) test092_split2) test092_split3)

#print axioms cert092
end Colouring.Continuum.Residual.Support
