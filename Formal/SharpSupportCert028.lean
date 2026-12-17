module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 57 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test028_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .later) (.leaf .later)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .later) (.leaf .later))))), ?_⟩
  decide +kernel

private theorem test028_split1 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .later) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test028_split2 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test028_split3 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

theorem cert028 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinW (joinY (joinX test028_split0 test028_split1) test028_split2) test028_split3)

#print axioms cert028
end Colouring.Continuum.Residual.Support
