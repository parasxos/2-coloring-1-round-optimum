module

public import SharpEulerBox

@[expose] public section


/-! R11 and R12. Closed cover of row 2. The kernel evaluates
the inequalities for each of the 94 leaves. -/
namespace Colouring.Continuum.Residual.Euler
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem row1_split0 : Covered (Box.span (90/1000) (96/1000)) (Box.span (64/1000) (68/1000)) (176/1000) (BoxLo (BoxLo (Box.span 0 1))) := by
  refine ⟨(.w (.w .leaf (.w .leaf .leaf)) (.w (.w .leaf .leaf) (.w .leaf (.w .leaf .leaf)))), ?_⟩
  decide +kernel

private theorem row1_split1 : Covered (Box.span (90/1000) (96/1000)) (Box.span (64/1000) (68/1000)) (176/1000) (BoxLo (BoxHi (BoxLo (Box.span 0 1)))) := by
  refine ⟨(.w (.w (.w .leaf (.y .leaf .leaf)) (.w (.y .leaf .leaf) (.y .leaf .leaf))) (.w (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y (.x .leaf .leaf) (.x .leaf .leaf))) (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y (.x (.w .leaf .leaf) (.w .leaf .leaf)) (.x (.w .leaf .leaf) (.w .leaf .leaf)))))), ?_⟩
  decide +kernel

private theorem row1_split2 : Covered (Box.span (90/1000) (96/1000)) (Box.span (64/1000) (68/1000)) (176/1000) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w .leaf (.y .leaf .leaf)) (.w .leaf (.y .leaf .leaf))) (.x (.w .leaf (.y .leaf .leaf)) (.w .leaf (.y .leaf .leaf)))) (.y (.x (.w (.y .leaf .leaf) (.y .leaf .leaf)) (.w (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.w (.y .leaf .leaf) (.y .leaf .leaf)) (.w (.y .leaf .leaf) (.y .leaf .leaf))))), ?_⟩
  decide +kernel

private theorem row1_split3 : Covered (Box.span (90/1000) (96/1000)) (Box.span (64/1000) (68/1000)) (176/1000) (BoxHi (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.w (.y .leaf .leaf) (.y .leaf .leaf)) (.w (.y .leaf .leaf) (.y .leaf .leaf))) (.x (.w (.y .leaf .leaf) (.y .leaf .leaf)) (.w (.y .leaf .leaf) .leaf))) (.y (.x (.w (.y .leaf .leaf) .leaf) (.w .leaf .leaf)) (.x (.w .leaf .leaf) .leaf))), ?_⟩
  decide +kernel

private theorem row1_split4 : Covered (Box.span (90/1000) (96/1000)) (Box.span (64/1000) (68/1000)) (176/1000) (BoxHi (BoxHi (BoxHi (BoxLo (Box.span 0 1))))) := by
  refine ⟨(.w (.w (.y (.x .leaf .leaf) (.x .leaf .leaf)) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem row1_split5 : Covered (Box.span (90/1000) (96/1000)) (Box.span (64/1000) (68/1000)) (176/1000) (BoxHi (Box.span 0 1)) := by
  refine ⟨.leaf, ?_⟩
  decide +kernel

theorem cert1 : Covered (Box.span (90/1000) (96/1000)) (Box.span (64/1000) (68/1000)) (176/1000) (Box.span 0 1) :=
  (joinW (joinW row1_split0 (joinW row1_split1 (joinW (joinW row1_split2 row1_split3) row1_split4))) row1_split5)

#print axioms cert1
end Colouring.Continuum.Residual.Euler
