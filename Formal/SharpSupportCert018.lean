module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 42 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test018_split0 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .early))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early))) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.leaf .early))))) (.w (.leaf .infeasible) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test018_split1 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.x (.w (.leaf .infeasible) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .early))) (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible))))) (.w (.leaf .infeasible) (.y (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)))), ?_⟩
  decide +kernel

theorem cert018 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxLo (Box.span (68/1000) (125/1000))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) :=
  (joinY test018_split0 test018_split1)

#print axioms cert018
end Colouring.Continuum.Residual.Support
