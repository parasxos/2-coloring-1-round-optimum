module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 154 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test023_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.w (.leaf .early) (.leaf .later)))) (.leaf .later)) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test023_split1 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .later) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .later)) (.w (.leaf .early) (.leaf .early)))) (.leaf .later)) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early))) (.leaf .later))), ?_⟩
  decide +kernel

private theorem test023_split2 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.leaf .later) (.leaf .later)), ?_⟩
  decide +kernel

private theorem test023_split3 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .later) (.leaf .later))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .later) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))) (.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.y (.x (.leaf .later) (.leaf .later)) (.x (.leaf .later) (.leaf .early)))) (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test023_split4 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.leaf .later) (.w (.leaf .later) (.leaf .later))) (.x (.w (.leaf .later) (.leaf .later)) (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .infeasible)))))), ?_⟩
  decide +kernel

private theorem test023_split5 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.leaf .later)) (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later))))), ?_⟩
  decide +kernel

private theorem test023_split6 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.w (.leaf .infeasible) (.leaf .early)) (.leaf .infeasible))) (.leaf .later)) (.w (.y (.leaf .early) (.leaf .infeasible)) (.y (.x (.leaf .later) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test023_split7 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.leaf .later) (.y (.leaf .later) (.x (.leaf .later) (.leaf .later)))) (.w (.leaf .later) (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .later) (.leaf .final)))))), ?_⟩
  decide +kernel

private theorem test023_split8 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.leaf .later) (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .infeasible))))) (.y (.x (.w (.leaf .later) (.y (.x (.leaf .later) (.leaf .later)) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.leaf .later) (.leaf .final))))) (.w (.y (.leaf .later) (.leaf .later)) (.y (.x (.w (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)))) (.x (.w (.y (.x (.leaf .later) (.leaf .final)) (.leaf .final)) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.w (.leaf .final) (.leaf .final))))), ?_⟩
  decide +kernel

private theorem test023_split9 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.leaf .later) (.leaf .infeasible)) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test023_split10 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxLo (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.y (.x (.w (.y (.leaf .early) (.leaf .infeasible)) (.y (.x (.leaf .later) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.w (.y (.leaf .later) (.leaf .infeasible)) (.y (.x (.leaf .later) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert023 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxHi (Box.span (68/1000) (125/1000))) (BoxHi (BoxLo (BoxLo (Box.span 0 1)))) :=
  (joinY (joinX (joinW (joinY test023_split0 test023_split1) test023_split2) (joinW test023_split3 test023_split4)) (joinX (joinW (joinY test023_split5 test023_split6) (joinY test023_split7 (joinX test023_split8 test023_split9))) test023_split10))

#print axioms cert023
end Colouring.Continuum.Residual.Support
