module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 50 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test086_split0 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .infeasible)))))) (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .later))) (.x (.w (.y (.leaf .later) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .later) (.leaf .infeasible))) (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))) (.y (.x (.leaf .later) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))))), ?_⟩
  decide +kernel

private theorem test086_split1 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.y (.x (.leaf .later) (.w (.leaf .early) (.leaf .infeasible))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))) (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert086 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY test086_split0 test086_split1)

#print axioms cert086
end Colouring.Continuum.Residual.Support
