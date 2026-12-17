module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 51 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test088_split0 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later))) (.w (.y (.x (.w (.leaf .later) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))) (.y (.x (.w (.leaf .later) (.leaf .early)) (.leaf .early)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test088_split1 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.leaf .early) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test088_split2 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.leaf .later) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .infeasible))) (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert088 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY (joinX test088_split0 test088_split1) test088_split2)

#print axioms cert088
end Colouring.Continuum.Residual.Support
