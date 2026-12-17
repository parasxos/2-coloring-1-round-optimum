module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 57 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test094_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.leaf .later) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test094_split1 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final)))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))))))), ?_⟩
  decide +kernel

private theorem test094_split2 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test094_split3 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))))) (.w (.leaf .later) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test094_split4 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.y (.leaf .later) (.leaf .later)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

theorem cert094 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinY test094_split0 (joinX test094_split1 (joinW test094_split2 (joinY test094_split3 test094_split4))))

#print axioms cert094
end Colouring.Continuum.Residual.Support
