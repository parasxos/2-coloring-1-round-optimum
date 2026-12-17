module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 46 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test036_split0 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later))) (.w (.leaf .later) (.leaf .later))) (.leaf .later)) (.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later))) (.leaf .later)) (.leaf .later))) (.w (.leaf .later) (.leaf .later))) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test036_split1 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later))) (.leaf .later)) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test036_split2 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.leaf .later) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test036_split3 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.leaf .later) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test036_split4 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later))), ?_⟩
  decide +kernel

theorem cert036 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (Box.span 0 1)))) :=
  (joinW (joinY (joinX (joinW test036_split0 test036_split1) test036_split2) test036_split3) test036_split4)

#print axioms cert036
end Colouring.Continuum.Residual.Support
