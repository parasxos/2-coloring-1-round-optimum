module

public import SharpEulerBox

@[expose] public section


/-! R11 and R12. Closed cover of row 4. The kernel evaluates
the inequalities for each of the 168 leaves. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem row3_split0 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (BoxLo (BoxLo (Box.span 0 1))) := by
  refine ⟨(.w (.w .leaf (.w .leaf .leaf)) (.w (.w .leaf .leaf) (.w (.y .leaf .leaf) (.y (.x .leaf .leaf) (.x .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row3_split1 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w .leaf .leaf) (.w .leaf .leaf)) (.x (.w .leaf .leaf) .leaf)) (.y (.x (.w .leaf (.y .leaf .leaf)) (.w .leaf .leaf)) (.x (.w .leaf (.y .leaf .leaf)) (.w .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row3_split2 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (BoxLo (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y .leaf .leaf) (.y .leaf .leaf)) (.w (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.w (.y .leaf .leaf) (.y .leaf .leaf)) (.w (.y .leaf .leaf) (.y .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row3_split3 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (BoxHi (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y (.x (.w .leaf .leaf) (.w .leaf .leaf)) (.x (.w .leaf .leaf) .leaf))) (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y (.x .leaf .leaf) (.x .leaf .leaf)))) (.x (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y (.x (.w .leaf .leaf) .leaf) (.x (.w .leaf .leaf) .leaf))) (.w (.y (.x .leaf .leaf) .leaf) (.y (.x .leaf .leaf) (.x .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row3_split4 : Covered (Box.span (104/1000) (116/1000)) (BoxLo (Box.span (60/1000) (68/1000))) (168/1000) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w .leaf (.y .leaf .leaf)) (.w .leaf .leaf)) (.x (.w .leaf .leaf) (.w .leaf .leaf))) (.y (.x (.w (.y .leaf .leaf) (.y .leaf .leaf)) (.w .leaf .leaf)) (.x (.w .leaf .leaf) (.w .leaf .leaf)))) (.w (.y (.x (.w .leaf .leaf) .leaf) (.x (.w .leaf .leaf) .leaf)) (.y (.x (.w .leaf .leaf) .leaf) (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row3_split5 : Covered (Box.span (104/1000) (116/1000)) (BoxHi (Box.span (60/1000) (68/1000))) (168/1000) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.x (.w (.y (.x (.w .leaf .leaf) (.w .leaf .leaf)) (.x (.w .leaf .leaf) .leaf)) (.y (.x (.w .leaf .leaf) (.w .leaf .leaf)) (.x (.w .leaf .leaf) .leaf))) (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y (.x .leaf .leaf) (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row3_split6 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.x (.w (.y (.x (.w (.y .leaf .leaf) .leaf) (.w .leaf .leaf)) (.x (.w .leaf .leaf) .leaf)) (.y (.x .leaf .leaf) (.x .leaf .leaf))) (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y .leaf .leaf))) (.x (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y .leaf .leaf)) (.w (.y .leaf .leaf) .leaf))), ?_⟩
  decide +kernel

private theorem row3_split7 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.x (.w (.y .leaf .leaf) .leaf) .leaf) (.x .leaf .leaf)) (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem row3_split8 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (BoxHi (Box.span 0 1)) := by
  refine ⟨.leaf, ?_⟩
  decide +kernel

theorem cert3 : Covered (Box.span (104/1000) (116/1000)) (Box.span (60/1000) (68/1000)) (168/1000) (Box.span 0 1) :=
  (joinW (joinW row3_split0 (joinW (joinW row3_split1 (joinW row3_split2 row3_split3)) (joinW (joinW (joinY row3_split4 row3_split5) row3_split6) row3_split7))) row3_split8)

#print axioms cert3
end Colouring.Continuum.Residual.Euler
