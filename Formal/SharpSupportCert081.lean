module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 25 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test081_split0 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.y (.x (.leaf .later) (.w (.leaf .final) (.leaf .infeasible))) (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.leaf .early) (.leaf .infeasible))))) (.y (.leaf .later) (.x (.leaf .later) (.leaf .infeasible))))), ?_⟩
  decide +kernel

theorem cert081 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  test081_split0

#print axioms cert081
end Colouring.Continuum.Residual.Support
