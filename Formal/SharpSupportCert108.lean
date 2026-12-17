module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 154 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test108_split0 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.leaf .later) (.x (.w (.y (.leaf .later) (.leaf .final)) (.y (.leaf .later) (.leaf .final))) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test108_split1 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.leaf .later), ?_⟩
  decide +kernel

private theorem test108_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.leaf .final) (.y (.leaf .early) (.x (.leaf .later) (.w (.y (.leaf .later) (.x (.w (.leaf .final) (.y (.leaf .early) (.x (.leaf .early) (.w (.leaf .final) (.y (.leaf .early) (.leaf .infeasible)))))) (.w (.leaf .final) (.y (.x (.leaf .later) (.w (.leaf .final) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)))))) (.y (.leaf .early) (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .infeasible))) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible)))))))), ?_⟩
  decide +kernel

private theorem test108_split3 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.leaf .final) (.x (.leaf .final) (.w (.leaf .final) (.y (.leaf .final) (.x (.leaf .final) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test108_split4 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .later))) (.leaf .later)) (.w (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .infeasible))) (.leaf .early))) (.x (.w (.y (.x (.leaf .early) (.w (.leaf .final) (.leaf .infeasible))) (.x (.leaf .final) (.leaf .infeasible))) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.leaf .early) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test108_split5 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .final) (.y (.leaf .early) (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)))) (.w (.y (.leaf .final) (.x (.leaf .final) (.leaf .infeasible))) (.leaf .infeasible))) (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test108_split6 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test108_split7 : Covered (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.leaf .final) (.w (.leaf .final) (.y (.x (.leaf .later) (.w (.leaf .final) (.y (.leaf .early) (.leaf .infeasible)))) (.x (.w (.leaf .final) (.leaf .infeasible)) (.w (.leaf .infeasible) (.leaf .infeasible))))))) (.y (.leaf .later) (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)))) (.leaf .later)) (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))))), ?_⟩
  decide +kernel

private theorem test108_split8 : Covered (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .final) (.y (.leaf .later) (.x (.w (.leaf .final) (.leaf .early)) (.w (.leaf .final) (.leaf .infeasible))))) (.w (.leaf .final) (.y (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))) (.x (.w (.leaf .final) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test108_split9 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .final) (.y (.x (.leaf .final) (.w (.leaf .final) (.leaf .infeasible))) (.x (.leaf .final) (.leaf .infeasible)))) (.w (.leaf .final) (.leaf .infeasible))) (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.y (.x (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert108 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW test108_split0 (joinY test108_split1 (joinX test108_split2 (joinW test108_split3 (joinY test108_split4 test108_split5))))) (joinW test108_split6 (joinY (joinX test108_split7 test108_split8) test108_split9)))

#print axioms cert108
end Colouring.Continuum.Residual.Support
