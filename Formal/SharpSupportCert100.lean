module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 166 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test100_split0 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.leaf .later), ?_⟩
  decide +kernel

private theorem test100_split1 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .final) (.leaf .final)))))) (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test100_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test100_split3 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test100_split4 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test100_split5 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))) (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test100_split6 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final)))) (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test100_split7 : Covered (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final)))) (.y (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .final))) (.y (.leaf .later) (.leaf .final))) (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test100_split8 : Covered (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test100_split9 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

theorem cert100 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinX (joinW (joinY test100_split0 test100_split1) (joinY test100_split2 test100_split3)) (joinW (joinY (joinX test100_split4 test100_split5) test100_split6) (joinY (joinX test100_split7 test100_split8) test100_split9)))

#print axioms cert100
end Colouring.Continuum.Residual.Support
