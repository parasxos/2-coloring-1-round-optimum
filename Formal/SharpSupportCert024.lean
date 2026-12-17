module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 19 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test024_split0 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxLo (BoxLo (Box.span 0 1))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .infeasible) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.w (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert024 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxLo (BoxLo (Box.span 0 1))) :=
  test024_split0

#print axioms cert024
end Colouring.Continuum.Residual.Support
