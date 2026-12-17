module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 92 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test034_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test034_split1 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test034_split2 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test034_split3 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test034_split4 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

theorem cert034 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW test034_split0 test034_split1) (joinW (joinY test034_split2 test034_split3) test034_split4))

#print axioms cert034
end Colouring.Continuum.Residual.Support
