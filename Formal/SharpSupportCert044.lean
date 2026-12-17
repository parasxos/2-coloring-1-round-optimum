module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 125 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test044_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.leaf .early) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test044_split1 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test044_split2 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test044_split3 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test044_split4 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .later) (.w (.leaf .later) (.leaf .later)))) (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test044_split5 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.leaf .later))))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.w (.y (.x (.leaf .early) (.leaf .later)) (.leaf .later)) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test044_split6 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)))) (.x (.leaf .later) (.leaf .later))), ?_⟩
  decide +kernel

theorem cert044 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY (joinX test044_split0 (joinW test044_split1 (joinY test044_split2 test044_split3))) (joinX test044_split4 (joinW test044_split5 test044_split6)))

#print axioms cert044
end Colouring.Continuum.Residual.Support
