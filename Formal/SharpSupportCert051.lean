module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 104 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test051_split0 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .final) (.leaf .infeasible))))))) (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible))) (.y (.leaf .early) (.leaf .infeasible))))))), ?_⟩
  decide +kernel

private theorem test051_split1 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.y (.leaf .final) (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible))))))), ?_⟩
  decide +kernel

private theorem test051_split2 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .infeasible))) (.leaf .early)))) (.y (.leaf .early) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test051_split3 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .early) (.w (.leaf .final) (.leaf .infeasible)))) (.leaf .later))) (.x (.w (.y (.leaf .final) (.x (.leaf .final) (.w (.leaf .final) (.leaf .infeasible)))) (.y (.leaf .later) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))) (.y (.leaf .later) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)))) (.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test051_split4 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .later) (.w (.leaf .final) (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible))))) (.x (.w (.leaf .final) (.y (.leaf .final) (.leaf .infeasible))) (.w (.leaf .final) (.leaf .infeasible))))) (.w (.leaf .final) (.y (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))) (.x (.w (.leaf .final) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test051_split5 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)), ?_⟩
  decide +kernel

theorem cert051 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY test051_split0 (joinX (joinW test051_split1 (joinY test051_split2 test051_split3)) (joinW test051_split4 test051_split5)))

#print axioms cert051
end Colouring.Continuum.Residual.Support
