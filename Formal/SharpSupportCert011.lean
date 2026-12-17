module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 119 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test011_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test011_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test011_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test011_split3 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.leaf .later)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test011_split4 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .later) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))) (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)))), ?_⟩
  decide +kernel

theorem cert011 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1)))))) :=
  (joinX (joinW (joinY test011_split0 test011_split1) (joinY test011_split2 test011_split3)) test011_split4)

#print axioms cert011
end Colouring.Continuum.Residual.Support
