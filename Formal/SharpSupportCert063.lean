module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 49 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test063_split0 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.w (.leaf .later) (.leaf .later)))))), ?_⟩
  decide +kernel

private theorem test063_split1 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))))))), ?_⟩
  decide +kernel

private theorem test063_split2 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.w (.leaf .early) (.leaf .later)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))))), ?_⟩
  decide +kernel

theorem cert063 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY test063_split0 (joinX test063_split1 test063_split2))

#print axioms cert063
end Colouring.Continuum.Residual.Support
