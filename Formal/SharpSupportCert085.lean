module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 127 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test085_split0 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.leaf .later)) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.leaf .later)))) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .early))) (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible)))))))), ?_⟩
  decide +kernel

private theorem test085_split1 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .final)))) (.w (.y (.leaf .later) (.x (.leaf .final) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .infeasible)))))) (.y (.x (.leaf .later) (.w (.y (.leaf .early) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible))))) (.x (.leaf .final) (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))))))), ?_⟩
  decide +kernel

private theorem test085_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .early) (.leaf .early))))) (.y (.leaf .later) (.x (.leaf .final) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))))) (.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final)) (.leaf .final)) (.w (.y (.x (.leaf .final) (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))))), ?_⟩
  decide +kernel

private theorem test085_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .later) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .infeasible)))))) (.w (.y (.leaf .later) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.x (.leaf .later) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))))), ?_⟩
  decide +kernel

private theorem test085_split4 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .later) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test085_split5 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .later) (.w (.leaf .early) (.leaf .early))) (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.x (.w (.leaf .later) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert085 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY test085_split0 (joinX (joinW test085_split1 test085_split2) (joinW (joinY test085_split3 test085_split4) test085_split5)))

#print axioms cert085
end Colouring.Continuum.Residual.Support
