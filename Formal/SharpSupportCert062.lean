module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 138 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test062_split0 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.leaf .later) (.leaf .later))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .later)) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.x (.leaf .later) (.leaf .early)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)))) (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later))))), ?_⟩
  decide +kernel

private theorem test062_split1 : Covered (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later)) (.y (.x (.leaf .later) (.leaf .later)) (.leaf .later))) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))), ?_⟩
  decide +kernel

private theorem test062_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))))))), ?_⟩
  decide +kernel

private theorem test062_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test062_split4 : Covered (BoxHi (BoxLo (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))))) (.x (.w (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))))) (.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.leaf .early) (.leaf .infeasible)) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible))))), ?_⟩
  decide +kernel

private theorem test062_split5 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.y (.leaf .later) (.leaf .later)))) (.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test062_split6 : Covered (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.leaf .later)) (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .early) (.leaf .early)))))) (.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.leaf .later) (.w (.leaf .early) (.y (.leaf .early) (.leaf .infeasible)))) (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test062_split7 : Covered (BoxLo (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.leaf .later) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.x (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .infeasible)))) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.y (.x (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test062_split8 : Covered (BoxHi (BoxHi (BoxHi (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

theorem cert062 : Covered (BoxHi (BoxHi (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW test062_split0 (joinY test062_split1 (joinX test062_split2 (joinW test062_split3 test062_split4)))) (joinW test062_split5 (joinY test062_split6 (joinX test062_split7 test062_split8))))

#print axioms cert062
end Colouring.Continuum.Residual.Support
