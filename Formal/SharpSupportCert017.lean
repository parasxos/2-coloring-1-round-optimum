module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 126 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test017_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .later) (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later))) (.w (.leaf .later) (.leaf .later))) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.leaf .later))) (.leaf .later))) (.x (.w (.y (.leaf .later) (.leaf .later)) (.leaf .later)) (.w (.y (.x (.leaf .later) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .later) (.w (.leaf .early) (.leaf .early)))) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test017_split1 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .later) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.leaf .later)) (.leaf .later))) (.w (.leaf .later) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test017_split2 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later))) (.w (.leaf .later) (.leaf .later))) (.leaf .later)) (.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later))) (.w (.leaf .later) (.leaf .later))) (.leaf .later))) (.w (.leaf .later) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test017_split3 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.leaf .later) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test017_split4 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test017_split5 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.leaf .later)) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early))) (.y (.x (.leaf .later) (.w (.leaf .early) (.leaf .early))) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test017_split6 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.leaf .later)) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test017_split7 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.leaf .later))))) (.x (.leaf .later) (.w (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

theorem cert017 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxLo (Box.span 0 1)))) :=
  (joinX (joinW test017_split0 (joinY (joinX (joinW test017_split1 test017_split2) test017_split3) test017_split4)) (joinW (joinY test017_split5 test017_split6) test017_split7))

#print axioms cert017
end Colouring.Continuum.Residual.Support
