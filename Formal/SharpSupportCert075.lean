module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 79 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test075_split0 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test075_split1 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test075_split2 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test075_split3 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

theorem cert075 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinW (joinY test075_split0 test075_split1) (joinY test075_split2 test075_split3))

#print axioms cert075
end Colouring.Continuum.Residual.Support
