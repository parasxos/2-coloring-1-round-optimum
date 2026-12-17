module

public import SharpEulerBox

@[expose] public section


/-! R11 and R12. Closed cover of row 6. The kernel evaluates
the inequalities for each of the 298 leaves. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem row5_split0 : Covered (Box.span (96/1000) (125/1000)) (Box.span (68/1000) (81/1000)) (105/676) (BoxLo (BoxLo (Box.span 0 1))) := by
  refine ⟨(.w (.w .leaf (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf))) (.w (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)) (.x (.y (.w (.x .leaf .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.w .leaf (.x (.y .leaf .leaf) .leaf))) (.y (.w .leaf (.x .leaf .leaf)) .leaf)))), ?_⟩
  decide +kernel

private theorem row5_split1 : Covered (BoxLo (Box.span (96/1000) (125/1000))) (Box.span (68/1000) (81/1000)) (105/676) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.w (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)) (.x (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf (.x .leaf .leaf))) (.y (.w .leaf .leaf) (.w .leaf .leaf)))) (.w (.x (.y (.w .leaf .leaf) .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf (.x .leaf .leaf))) (.y (.w .leaf .leaf) .leaf)))), ?_⟩
  decide +kernel

private theorem row5_split2 : Covered (BoxHi (Box.span (96/1000) (125/1000))) (Box.span (68/1000) (81/1000)) (105/676) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.w (.x (.y .leaf .leaf) .leaf) (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf .leaf))) .leaf), ?_⟩
  decide +kernel

private theorem row5_split3 : Covered (BoxLo (Box.span (96/1000) (125/1000))) (BoxLo (Box.span (68/1000) (81/1000))) (105/676) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.y (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.w (.x .leaf .leaf) (.x (.y .leaf .leaf) .leaf)) (.w (.x .leaf .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row5_split4 : Covered (BoxLo (BoxLo (Box.span (96/1000) (125/1000)))) (BoxLo (Box.span (68/1000) (81/1000))) (105/676) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) (.w .leaf (.x .leaf .leaf))) (.y (.w .leaf .leaf) (.w .leaf .leaf)))) (.w (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf (.w .leaf .leaf))) (.x (.y (.w .leaf (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w .leaf .leaf) (.w .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row5_split5 : Covered (BoxHi (BoxLo (Box.span (96/1000) (125/1000)))) (BoxLo (Box.span (68/1000) (81/1000))) (105/676) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf .leaf))) (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) .leaf) .leaf))), ?_⟩
  decide +kernel

private theorem row5_split6 : Covered (BoxLo (Box.span (96/1000) (125/1000))) (BoxHi (Box.span (68/1000) (81/1000))) (105/676) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.x (.y (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) .leaf))) (.y (.w (.x .leaf .leaf) (.x (.y .leaf .leaf) .leaf)) .leaf)) (.x (.y (.w (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)) (.x (.y (.w (.x .leaf .leaf) .leaf) .leaf) .leaf)) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf))), ?_⟩
  decide +kernel

private theorem row5_split7 : Covered (BoxHi (Box.span (96/1000) (125/1000))) (Box.span (68/1000) (81/1000)) (105/676) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.w (.x (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf (.x .leaf .leaf))) (.y (.w .leaf .leaf) .leaf)) (.x (.y (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf))) .leaf), ?_⟩
  decide +kernel

private theorem row5_split8 : Covered (BoxLo (BoxLo (Box.span (96/1000) (125/1000)))) (BoxLo (BoxLo (Box.span (68/1000) (81/1000)))) (105/676) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf)))) (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w (.x .leaf .leaf) .leaf) (.w (.x .leaf .leaf) .leaf)))), ?_⟩
  decide +kernel

private theorem row5_split9 : Covered (BoxLo (BoxLo (Box.span (96/1000) (125/1000)))) (BoxHi (BoxLo (Box.span (68/1000) (81/1000)))) (105/676) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) .leaf)) (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem row5_split10 : Covered (BoxHi (BoxLo (Box.span (96/1000) (125/1000)))) (BoxLo (Box.span (68/1000) (81/1000))) (105/676) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.w (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) .leaf) .leaf)) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem row5_split11 : Covered (BoxLo (Box.span (96/1000) (125/1000))) (BoxLo (Box.span (68/1000) (81/1000))) (105/676) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.y (.w (.x (.y (.w (.x .leaf .leaf) .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)) (.x (.y .leaf .leaf) .leaf)) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem row5_split12 : Covered (BoxLo (Box.span (96/1000) (125/1000))) (BoxHi (Box.span (68/1000) (81/1000))) (105/676) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.x (.y (.w .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem row5_split13 : Covered (BoxHi (Box.span (96/1000) (125/1000))) (Box.span (68/1000) (81/1000)) (105/676) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.w (.x (.y (.w .leaf .leaf) .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem row5_split14 : Covered (Box.span (96/1000) (125/1000)) (Box.span (68/1000) (81/1000)) (105/676) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.y (.w (.x (.y (.w .leaf .leaf) .leaf) .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem row5_split15 : Covered (Box.span (96/1000) (125/1000)) (Box.span (68/1000) (81/1000)) (105/676) (BoxHi (Box.span 0 1)) := by
  refine ⟨.leaf, ?_⟩
  decide +kernel

theorem cert5 : Covered (Box.span (96/1000) (125/1000)) (Box.span (68/1000) (81/1000)) (105/676) (Box.span 0 1) :=
  (joinW (joinW row5_split0 (joinW (joinW (joinX row5_split1 row5_split2) (joinX (joinY (joinW row5_split3 (joinX row5_split4 row5_split5)) row5_split6) row5_split7)) (joinW (joinX (joinY (joinW (joinX (joinY row5_split8 row5_split9) row5_split10) row5_split11) row5_split12) row5_split13) row5_split14))) row5_split15)

#print axioms cert5
end Colouring.Continuum.Residual.Euler
