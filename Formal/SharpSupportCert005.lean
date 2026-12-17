module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 101 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test005_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test005_split1 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test005_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test005_split3 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test005_split4 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test005_split5 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

theorem cert005 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) :=
  (joinY (joinX test005_split0 test005_split1) (joinX (joinW test005_split2 test005_split3) (joinW test005_split4 test005_split5)))

#print axioms cert005
end Colouring.Continuum.Residual.Support
