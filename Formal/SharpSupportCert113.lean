module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 131 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test113_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .early)) (.leaf .early))) (.x (.leaf .early) (.w (.leaf .later) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test113_split1 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .early)))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test113_split2 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .later)) (.leaf .later)) (.leaf .later)) (.w (.y (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible))) (.leaf .early))) (.x (.w (.y (.leaf .later) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.leaf .early) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test113_split3 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxLo (Box.span (68/1000) (125/1000))) (BoxHi (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test113_split4 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .early) (.leaf .early))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.leaf .early))) (.x (.w (.leaf .later) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))) (.y (.leaf .early) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .later) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test113_split5 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test113_split6 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxLo (Box.span (68/1000) (125/1000))) (BoxHi (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.leaf .infeasible), ?_⟩
  decide +kernel

private theorem test113_split7 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))) (.leaf .early)) (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))) (.y (.leaf .early) (.x (.leaf .early) (.leaf .infeasible)))) (.w (.y (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test113_split8 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test113_split9 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test113_split10 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.w (.leaf .infeasible) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test113_split11 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.leaf .infeasible), ?_⟩
  decide +kernel

private theorem test113_split12 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxHi (BoxLo (BoxHi (Box.span 0 1)))) := by
  refine ⟨(.leaf .infeasible), ?_⟩
  decide +kernel

private theorem test113_split13 : Covered (BoxHi (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxLo (BoxHi (Box.span 0 1))) := by
  refine ⟨(.leaf .infeasible), ?_⟩
  decide +kernel

private theorem test113_split14 : Covered (Box.span 0 (96/1000)) (Box.span (68/1000) (125/1000)) (BoxHi (BoxHi (Box.span 0 1))) := by
  refine ⟨(.leaf .early), ?_⟩
  decide +kernel

theorem cert113 : Covered (Box.span 0 (96/1000)) (Box.span (68/1000) (125/1000)) (BoxHi (Box.span 0 1)) :=
  (joinW (joinY (joinX (joinW (joinY (joinX test113_split0 test113_split1) test113_split2) test113_split3) (joinW (joinY test113_split4 test113_split5) test113_split6)) (joinX (joinW (joinY (joinX (joinW (joinY test113_split7 test113_split8) test113_split9) test113_split10) test113_split11) test113_split12) test113_split13)) test113_split14)

#print axioms cert113
end Colouring.Continuum.Residual.Support
