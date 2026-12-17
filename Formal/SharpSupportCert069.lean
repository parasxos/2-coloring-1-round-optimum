module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 164 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test069_split0 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.w (.leaf .early) (.leaf .later))) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible)))) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test069_split1 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .early) (.leaf .infeasible)))) (.y (.x (.w (.leaf .later) (.leaf .final)) (.w (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible))) (.y (.x (.leaf .later) (.leaf .early)) (.leaf .infeasible)))) (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible))))) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test069_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))))) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .final))) (.w (.y (.leaf .later) (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.x (.leaf .final) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.leaf .final) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test069_split3 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.leaf .later) (.leaf .final))) (.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .final) (.w (.y (.leaf .early) (.leaf .infeasible)) (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))))) (.y (.x (.leaf .final) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .infeasible))) (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))) (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test069_split4 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.leaf .final) (.leaf .final)) (.w (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test069_split5 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))))) (.w (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible))) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))) (.x (.w (.y (.x (.w (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test069_split6 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test069_split7 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.w (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test069_split8 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .later) (.x (.leaf .early) (.leaf .infeasible))) (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert069 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW (joinY test069_split0 test069_split1) (joinY (joinX (joinW test069_split2 (joinY test069_split3 test069_split4)) (joinW test069_split5 test069_split6)) test069_split7)) test069_split8)

#print axioms cert069
end Colouring.Continuum.Residual.Support
