module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 139 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test026_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test026_split1 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test026_split2 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test026_split3 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test026_split4 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test026_split5 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later))))), ?_⟩
  decide +kernel

private theorem test026_split6 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .later) (.leaf .later)) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))) (.y (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .later) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)))), ?_⟩
  decide +kernel

theorem cert026 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY (joinX test026_split0 (joinW test026_split1 test026_split2)) (joinX (joinW (joinY test026_split3 test026_split4) test026_split5) test026_split6))

#print axioms cert026
end Colouring.Continuum.Residual.Support
