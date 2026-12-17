module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 110 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test083_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test083_split1 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test083_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.leaf .later))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.leaf .later)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test083_split3 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.w (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test083_split4 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))) (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test083_split5 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

theorem cert083 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY (joinX (joinW (joinY (joinX test083_split0 test083_split1) test083_split2) test083_split3) test083_split4) test083_split5)

#print axioms cert083
end Colouring.Continuum.Residual.Support
