module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 110 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test059_split0 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test059_split1 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test059_split2 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test059_split3 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test059_split4 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.leaf .later)) (.leaf .later))) (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test059_split5 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .later)) (.w (.leaf .early) (.leaf .later))) (.x (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

theorem cert059 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY (joinX (joinW test059_split0 (joinY test059_split1 test059_split2)) test059_split3) (joinX test059_split4 test059_split5))

#print axioms cert059
end Colouring.Continuum.Residual.Support
