module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 72 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test109_split0 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.leaf .final) (.leaf .final)), ?_⟩
  decide +kernel

private theorem test109_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.leaf .final), ?_⟩
  decide +kernel

private theorem test109_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.leaf .final) (.x (.leaf .final) (.w (.leaf .final) (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))))) (.y (.x (.w (.y (.leaf .early) (.leaf .later)) (.leaf .early)) (.w (.y (.x (.leaf .early) (.w (.y (.leaf .early) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible))) (.x (.w (.y (.x (.w (.leaf .final) (.y (.leaf .early) (.leaf .infeasible))) (.w (.leaf .infeasible) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)))), ?_⟩
  decide +kernel

private theorem test109_split3 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))))) (BoxLo (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.w (.y (.x (.w (.leaf .final) (.y (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.leaf .final) (.leaf .infeasible))) (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test109_split4 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .final) (.w (.leaf .infeasible) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test109_split5 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.leaf .final) (.w (.leaf .final) (.leaf .infeasible))) (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test109_split6 : Covered (BoxLo (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.leaf .final) (.x (.leaf .final) (.leaf .infeasible))) (.leaf .infeasible)) (.leaf .infeasible)), ?_⟩
  decide +kernel

private theorem test109_split7 : Covered (BoxHi (BoxLo (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.leaf .final) (.x (.leaf .final) (.leaf .infeasible))) (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert109 : Covered (BoxLo (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) :=
  (joinX (joinW test109_split0 (joinY (joinX (joinW test109_split1 (joinY (joinX test109_split2 test109_split3) test109_split4)) test109_split5) test109_split6)) test109_split7)

#print axioms cert109
end Colouring.Continuum.Residual.Support
