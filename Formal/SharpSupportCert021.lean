module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 56 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test021_split0 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .later) (.leaf .early)))) (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test021_split1 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .early)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)))) (.x (.w (.leaf .later) (.leaf .later)) (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.leaf .later))))), ?_⟩
  decide +kernel

private theorem test021_split2 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .infeasible) (.leaf .early)) (.leaf .infeasible))) (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .later)) (.w (.leaf .early) (.leaf .later))) (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.y (.leaf .later) (.leaf .infeasible))) (.leaf .infeasible)))), ?_⟩
  decide +kernel

theorem cert021 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxLo (Box.span 0 1)))) :=
  (joinX (joinW test021_split0 test021_split1) test021_split2)

#print axioms cert021
end Colouring.Continuum.Residual.Support
