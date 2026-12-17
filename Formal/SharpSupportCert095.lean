module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 164 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test095_split0 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.leaf .later) (.leaf .final))))))))), ?_⟩
  decide +kernel

private theorem test095_split1 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.leaf .later), ?_⟩
  decide +kernel

private theorem test095_split2 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))))))), ?_⟩
  decide +kernel

private theorem test095_split3 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.x (.leaf .final) (.leaf .final))))))), ?_⟩
  decide +kernel

private theorem test095_split4 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))))) (.y (.leaf .later) (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))))))))), ?_⟩
  decide +kernel

private theorem test095_split5 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test095_split6 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .final)))) (.y (.leaf .later) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))))) (.x (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test095_split7 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test095_split8 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test095_split9 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

theorem cert095 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX test095_split0 (joinW (joinY test095_split1 (joinX test095_split2 test095_split3)) (joinY test095_split4 (joinX (joinW test095_split5 test095_split6) (joinW (joinY test095_split7 test095_split8) test095_split9)))))

#print axioms cert095
end Colouring.Continuum.Residual.Support
