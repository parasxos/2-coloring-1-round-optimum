module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 95 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test013_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test013_split1 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test013_split2 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test013_split3 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .later)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .later) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later))) (.w (.leaf .later) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))) (.x (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test013_split4 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .later)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

theorem cert013 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) :=
  (joinY (joinX (joinW test013_split0 test013_split1) test013_split2) (joinX test013_split3 test013_split4))

#print axioms cert013
end Colouring.Continuum.Residual.Support
