module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 157 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test042_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final)))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test042_split1 : Covered (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test042_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test042_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test042_split4 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .final) (.leaf .final)))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test042_split5 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test042_split6 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test042_split7 : Covered (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)), ?_⟩
  decide +kernel

theorem cert042 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinX (joinW test042_split0 (joinY test042_split1 (joinX test042_split2 test042_split3))) (joinW (joinY test042_split4 test042_split5) (joinY test042_split6 test042_split7)))

#print axioms cert042
end Colouring.Continuum.Residual.Support
