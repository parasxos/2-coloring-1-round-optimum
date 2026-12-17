module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 14 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test105_split0 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.w (.y (.leaf .final) (.leaf .infeasible)) (.leaf .final)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert105 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (Box.span 0 1)))) :=
  test105_split0

#print axioms cert105
end Colouring.Continuum.Residual.Support
