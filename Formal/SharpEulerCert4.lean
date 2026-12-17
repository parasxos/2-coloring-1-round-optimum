module

public import SharpEulerBox

@[expose] public section


/-! R11 and R12. Closed cover of row 5. The kernel evaluates
the inequalities for each of the 175 leaves. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem row4_split0 : Covered (Box.span (116/1000) (145/1000)) (Box.span (57/1000) (68/1000)) (168/1000) (BoxLo (BoxLo (Box.span 0 1))) := by
  refine ⟨(.w (.w .leaf (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf .leaf))) (.w (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)) (.x (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf (.x .leaf .leaf))) (.y (.w .leaf .leaf) (.w .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row4_split1 : Covered (Box.span (116/1000) (145/1000)) (Box.span (57/1000) (68/1000)) (168/1000) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.y (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf .leaf))) (.w (.x (.y .leaf .leaf) .leaf) (.x (.y (.w .leaf .leaf) .leaf) (.y .leaf .leaf)))) (.y (.w (.x .leaf .leaf) (.x (.y .leaf .leaf) .leaf)) (.w .leaf (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row4_split2 : Covered (BoxLo (Box.span (116/1000) (145/1000))) (BoxLo (Box.span (57/1000) (68/1000))) (168/1000) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.x (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf .leaf)) (.y (.w .leaf .leaf) (.w .leaf .leaf))) (.x (.y (.w (.x .leaf .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.w (.x .leaf .leaf) (.x (.y .leaf .leaf) .leaf))) (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row4_split3 : Covered (BoxLo (Box.span (116/1000) (145/1000))) (BoxHi (Box.span (57/1000) (68/1000))) (168/1000) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) (.w .leaf .leaf))) (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w .leaf .leaf) (.w .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row4_split4 : Covered (BoxHi (Box.span (116/1000) (145/1000))) (Box.span (57/1000) (68/1000)) (168/1000) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.w (.x (.y (.w .leaf .leaf) .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf .leaf))) (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) .leaf))), ?_⟩
  decide +kernel

private theorem row4_split5 : Covered (BoxLo (Box.span (116/1000) (145/1000))) (BoxLo (Box.span (57/1000) (68/1000))) (168/1000) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.x (.y (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) .leaf))) (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) .leaf))) (.x (.y (.w (.x (.y .leaf .leaf) .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) .leaf)) (.y (.w (.x .leaf .leaf) .leaf) .leaf))), ?_⟩
  decide +kernel

private theorem row4_split6 : Covered (BoxLo (Box.span (116/1000) (145/1000))) (BoxHi (Box.span (57/1000) (68/1000))) (168/1000) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)) (.x (.y (.w .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem row4_split7 : Covered (BoxHi (Box.span (116/1000) (145/1000))) (Box.span (57/1000) (68/1000)) (168/1000) (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.y (.w (.x (.y (.w .leaf .leaf) .leaf) .leaf) .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem row4_split8 : Covered (Box.span (116/1000) (145/1000)) (Box.span (57/1000) (68/1000)) (168/1000) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.x (.y (.w (.x (.y .leaf .leaf) .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem row4_split9 : Covered (Box.span (116/1000) (145/1000)) (Box.span (57/1000) (68/1000)) (168/1000) (BoxHi (Box.span 0 1)) := by
  refine ⟨.leaf, ?_⟩
  decide +kernel

theorem cert4 : Covered (Box.span (116/1000) (145/1000)) (Box.span (57/1000) (68/1000)) (168/1000) (Box.span 0 1) :=
  (joinW (joinW row4_split0 (joinW (joinW row4_split1 (joinX (joinY row4_split2 row4_split3) row4_split4)) (joinW (joinX (joinY row4_split5 row4_split6) row4_split7) row4_split8))) row4_split9)

#print axioms cert4
end Colouring.Continuum.Residual.Euler
