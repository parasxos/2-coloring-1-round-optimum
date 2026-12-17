module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 94 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test045_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))))) (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test045_split1 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test045_split2 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test045_split3 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test045_split4 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .early) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.w (.y (.x (.leaf .early) (.leaf .later)) (.leaf .later)) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)))), ?_⟩
  decide +kernel

theorem cert045 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY (joinX test045_split0 (joinW (joinY test045_split1 test045_split2) test045_split3)) test045_split4)

#print axioms cert045
end Colouring.Continuum.Residual.Support
