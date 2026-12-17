module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 127 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test064_split0 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))))))))), ?_⟩
  decide +kernel

private theorem test064_split1 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final))))))), ?_⟩
  decide +kernel

private theorem test064_split2 : Covered (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))))))), ?_⟩
  decide +kernel

private theorem test064_split3 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test064_split4 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test064_split5 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

theorem cert064 : Covered (BoxLo (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX test064_split0 (joinW test064_split1 (joinY test064_split2 (joinX (joinW test064_split3 test064_split4) test064_split5))))

#print axioms cert064
end Colouring.Continuum.Residual.Support
