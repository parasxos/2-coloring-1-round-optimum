module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 60 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test022_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.leaf .infeasible) (.leaf .early)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test022_split1 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.leaf .early) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test022_split2 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)))) (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test022_split3 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.leaf .infeasible) (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .infeasible) (.leaf .early))) (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible))))), ?_⟩
  decide +kernel

private theorem test022_split4 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.x (.w (.leaf .infeasible) (.y (.x (.w (.leaf .infeasible) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .infeasible) (.leaf .early))) (.x (.w (.leaf .infeasible) (.y (.leaf .early) (.leaf .infeasible))) (.leaf .infeasible)))) (.w (.leaf .infeasible) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert022 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) :=
  (joinY (joinX (joinW test022_split0 (joinY test022_split1 test022_split2)) test022_split3) test022_split4)

#print axioms cert022
end Colouring.Continuum.Residual.Support
