module

public import SharpEulerBox

@[expose] public section


/-! R11 and R12. Closed cover of row 3. The kernel evaluates
the inequalities for each of the 149 leaves. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem row2_split0 : Covered (Box.span (96/1000) (104/1000)) (Box.span (62/1000) (68/1000)) (168/1000) (BoxLo (BoxLo (Box.span 0 1))) := by
  refine ⟨(.w (.w .leaf (.w .leaf .leaf)) (.w (.w .leaf .leaf) (.w (.y .leaf .leaf) (.y (.w .leaf .leaf) .leaf)))), ?_⟩
  decide +kernel

private theorem row2_split1 : Covered (Box.span (96/1000) (104/1000)) (Box.span (62/1000) (68/1000)) (168/1000) (BoxLo (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row2_split2 : Covered (Box.span (96/1000) (104/1000)) (Box.span (62/1000) (68/1000)) (168/1000) (BoxHi (BoxLo (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf))) (.w (.x (.y .leaf .leaf) .leaf) (.x (.y .leaf .leaf) (.y .leaf .leaf)))) (.y (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) (.w .leaf .leaf)))) (.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) (.w .leaf .leaf)))))), ?_⟩
  decide +kernel

private theorem row2_split3 : Covered (Box.span (96/1000) (104/1000)) (BoxLo (Box.span (62/1000) (68/1000))) (168/1000) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.x (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf (.x .leaf .leaf))) (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf .leaf))) (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row2_split4 : Covered (Box.span (96/1000) (104/1000)) (BoxHi (Box.span (62/1000) (68/1000))) (168/1000) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.x (.y (.w .leaf (.x .leaf .leaf)) (.w .leaf (.x .leaf .leaf))) (.y (.w .leaf .leaf) (.w .leaf .leaf))) (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w .leaf .leaf) (.w .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row2_split5 : Covered (Box.span (96/1000) (104/1000)) (Box.span (62/1000) (68/1000)) (168/1000) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.y (.w (.x (.y (.w (.x .leaf .leaf) (.x .leaf .leaf)) (.w (.x .leaf .leaf) (.x .leaf .leaf))) (.y (.w (.x .leaf .leaf) .leaf) (.w .leaf .leaf))) (.x (.y (.w .leaf .leaf) (.w .leaf .leaf)) (.y .leaf .leaf))) (.w (.x (.y (.w (.x .leaf .leaf) .leaf) (.w .leaf .leaf)) (.y (.w .leaf .leaf) .leaf)) (.x (.y .leaf .leaf) (.y .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row2_split6 : Covered (Box.span (96/1000) (104/1000)) (Box.span (62/1000) (68/1000)) (168/1000) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.y (.w (.x (.y .leaf .leaf) .leaf) .leaf) (.w (.x .leaf .leaf) .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem row2_split7 : Covered (Box.span (96/1000) (104/1000)) (Box.span (62/1000) (68/1000)) (168/1000) (BoxHi (Box.span 0 1)) := by
  refine ⟨.leaf, ?_⟩
  decide +kernel

theorem cert2 : Covered (Box.span (96/1000) (104/1000)) (Box.span (62/1000) (68/1000)) (168/1000) (Box.span 0 1) :=
  (joinW (joinW row2_split0 (joinW (joinW row2_split1 row2_split2) (joinW (joinW (joinY row2_split3 row2_split4) row2_split5) row2_split6))) row2_split7)

#print axioms cert2
end Colouring.Continuum.Residual.Euler
