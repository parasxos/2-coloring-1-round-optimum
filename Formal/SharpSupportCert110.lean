module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 123 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test110_split0 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.leaf .later) (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)))) (.y (.x (.leaf .later) (.w (.leaf .later) (.y (.leaf .later) (.leaf .final)))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)))) (.w (.y (.x (.w (.leaf .later) (.y (.leaf .later) (.leaf .final))) (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final))) (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final))) (.y (.x (.w (.y (.leaf .later) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)))), ?_⟩
  decide +kernel

private theorem test110_split1 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.leaf .final) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test110_split2 : Covered (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .later) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))) (.x (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test110_split3 : Covered (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))) (.w (.y (.leaf .final) (.leaf .final)) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test110_split4 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test110_split5 : Covered (BoxLo (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test110_split6 : Covered (BoxHi (BoxHi (BoxLo (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .final))) (.x (.leaf .final) (.leaf .final))) (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final))), ?_⟩
  decide +kernel

private theorem test110_split7 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxHi (BoxLo (BoxHi (Box.span (68/1000) (125/1000))))) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.w (.y (.x (.leaf .final) (.leaf .final)) (.leaf .final)) (.leaf .final)) (.w (.leaf .final) (.leaf .infeasible))), ?_⟩
  decide +kernel

private theorem test110_split8 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.leaf .final) (.w (.leaf .final) (.leaf .infeasible))) (.x (.w (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible))) (.y (.x (.w (.y (.x (.w (.y (.x (.leaf .final) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.w (.y (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible)) (.leaf .infeasible))) (.x (.w (.leaf .infeasible) (.leaf .infeasible)) (.leaf .infeasible))), ?_⟩
  decide +kernel

theorem cert110 : Covered (BoxHi (BoxLo (Box.span 0 (96/1000)))) (BoxLo (BoxHi (Box.span (68/1000) (125/1000)))) (BoxHi (BoxHi (BoxLo (Box.span 0 1)))) :=
  (joinW (joinY (joinX (joinW (joinY (joinX (joinW (joinY test110_split0 test110_split1) test110_split2) test110_split3) test110_split4) test110_split5) test110_split6) test110_split7) test110_split8)

#print axioms cert110
end Colouring.Continuum.Residual.Support
