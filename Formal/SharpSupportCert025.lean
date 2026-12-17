module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 140 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test025_split0 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test025_split1 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test025_split2 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early))) (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test025_split3 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test025_split4 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test025_split5 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test025_split6 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

theorem cert025 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW (joinY test025_split0 test025_split1) test025_split2) (joinW (joinY test025_split3 (joinX test025_split4 test025_split5)) test025_split6))

#print axioms cert025
end Colouring.Continuum.Residual.Support
