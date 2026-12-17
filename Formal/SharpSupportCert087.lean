module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 57 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test087_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible)))) (.w (.y (.leaf .early) (.leaf .infeasible)) (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .infeasible)))) (.x (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test087_split1 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test087_split2 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test087_split3 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

theorem cert087 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinW (joinY (joinX test087_split0 test087_split1) test087_split2) test087_split3)

#print axioms cert087
end Colouring.Continuum.Residual.Support
