module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 30 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test068_split0 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .later))) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.leaf .later) (.y (.leaf .later) (.leaf .infeasible)))))) (.w (.y (.leaf .later) (.leaf .infeasible)) (.y (.x (.w (.leaf .early) (.leaf .later)) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test068_split1 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.y (.x (.leaf .later) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)), ?_⟩
  decide +kernel

theorem cert068 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY test068_split0 test068_split1)

#print axioms cert068
end Colouring.Continuum.Residual.Support
