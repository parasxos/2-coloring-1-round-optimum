module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 90 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test001_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.leaf .infeasible) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .infeasible) (.leaf .early))) (.x (.w (.leaf .infeasible) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .infeasible) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test001_split1 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .later)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .later)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test001_split2 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test001_split3 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test001_split4 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)) (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

theorem cert001 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) :=
  (joinX (joinW test001_split0 (joinY (joinX test001_split1 test001_split2) test001_split3)) test001_split4)

#print axioms cert001
end Colouring.Continuum.Residual.Support
