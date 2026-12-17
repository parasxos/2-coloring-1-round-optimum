module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 164 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test049_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final)))))))) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .final) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.leaf .later) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))))))), ?_⟩
  decide +kernel

private theorem test049_split1 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test049_split2 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))) (.y (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test049_split3 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test049_split4 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))))) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .final) (.leaf .final))))) (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test049_split5 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test049_split6 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .final) (.leaf .final))))) (.y (.x (.leaf .later) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final)) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test049_split7 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test049_split8 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test049_split9 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test049_split10 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

theorem cert049 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY (joinX test049_split0 (joinW (joinY test049_split1 (joinX test049_split2 test049_split3)) (joinY test049_split4 test049_split5))) (joinX (joinW (joinY (joinX test049_split6 test049_split7) test049_split8) test049_split9) test049_split10))

#print axioms cert049
end Colouring.Continuum.Residual.Support
