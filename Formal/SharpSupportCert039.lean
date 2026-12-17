module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 31 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test039_split0 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.leaf .later), ?_⟩
  decide +kernel

private theorem test039_split1 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.leaf .later), ?_⟩
  decide +kernel

private theorem test039_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.leaf .later), ?_⟩
  decide +kernel

private theorem test039_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))))) (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final))) (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)))))))), ?_⟩
  decide +kernel

theorem cert039 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinW test039_split0 (joinY test039_split1 (joinX test039_split2 test039_split3)))

#print axioms cert039
end Colouring.Continuum.Residual.Support
