module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 86 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test080_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test080_split1 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test080_split2 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.leaf .later)) (.w (.leaf .later) (.leaf .later)))) (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .later) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test080_split3 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .early)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test080_split4 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.leaf .early))) (.x (.w (.leaf .later) (.leaf .early)) (.leaf .later))), ?_⟩
  decide +kernel

theorem cert080 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinW (joinY (joinX (joinW test080_split0 test080_split1) test080_split2) test080_split3) test080_split4)

#print axioms cert080
end Colouring.Continuum.Residual.Support
