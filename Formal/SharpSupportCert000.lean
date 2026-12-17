module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 158 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test000_split0 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .early))) (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .infeasible)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.x (.w (.leaf .infeasible) (.leaf .early)) (.leaf .infeasible)) (.leaf .infeasible)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test000_split1 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.leaf .infeasible) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)))) (.w (.leaf .infeasible) (.y (.leaf .early) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test000_split2 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test000_split3 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test000_split4 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))) (.w (.leaf .early) (.leaf .later))) (.x (.w (.leaf .early) (.leaf .later)) (.w (.leaf .early) (.leaf .later))))), ?_⟩
  decide +kernel

private theorem test000_split5 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test000_split6 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .early))) (.x (.w (.leaf .infeasible) (.leaf .early)) (.w (.leaf .infeasible) (.leaf .early)))), ?_⟩
  decide +kernel

private theorem test000_split7 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early)) (.x (.w (.leaf .early) (.leaf .early)) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test000_split8 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .early) (.leaf .early)) (.leaf .early)) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.leaf .early))))) (.w (.leaf .early) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

theorem cert000 : Covered (BoxLo (Box.span 0 (96/1000))) (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))) (BoxLo (BoxLo (BoxLo (Box.span 0 1)))) :=
  (joinX (joinW (joinY test000_split0 test000_split1) (joinY (joinX test000_split2 test000_split3) (joinX test000_split4 test000_split5))) (joinW test000_split6 (joinY test000_split7 test000_split8)))

#print axioms cert000
end Colouring.Continuum.Residual.Support
