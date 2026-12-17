module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 94 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test084_split0 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later))) (.w (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test084_split1 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)))) (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test084_split2 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test084_split3 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .early) (.leaf .infeasible))))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .early) (.leaf .infeasible))) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test084_split4 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .later)) (.leaf .later)) (.w (.leaf .later) (.leaf .later))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test084_split5 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .early)))) (.y (.leaf .later) (.x (.leaf .early) (.leaf .early)))) (.w (.y (.x (.leaf .later) (.leaf .early)) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

theorem cert084 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinW (joinY (joinX (joinW test084_split0 test084_split1) test084_split2) test084_split3) (joinY test084_split4 test084_split5))

#print axioms cert084
end Colouring.Continuum.Residual.Support
