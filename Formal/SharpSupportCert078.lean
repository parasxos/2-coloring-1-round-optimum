module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 88 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test078_split0 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .later))) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later))))), ?_⟩
  decide +kernel

private theorem test078_split1 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test078_split2 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)))) (.x (.leaf .later) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test078_split3 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)))) (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))))))), ?_⟩
  decide +kernel

private theorem test078_split4 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))) (.y (.leaf .later) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))))), ?_⟩
  decide +kernel

theorem cert078 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW (joinY test078_split0 test078_split1) test078_split2) (joinW test078_split3 test078_split4))

#print axioms cert078
end Colouring.Continuum.Residual.Support
