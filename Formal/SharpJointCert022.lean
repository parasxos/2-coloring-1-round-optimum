module

public import SharpJointBox

@[expose] public section


/-! W16. The kernel checks 97 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Localize.Joint
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 18000000
set_option maxRecDepth 8192

private theorem test022_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.x (.x .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test022_split1 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.w (.y .leaf .leaf) .leaf) (.x .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test022_split2 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w .leaf .leaf), ?_⟩
  decide +kernel

private theorem test022_split3 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.y .leaf .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test022_split4 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.w (.w (.y .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test022_split5 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.y .leaf .leaf) .leaf) (.w (.w .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test022_split6 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test022_split7 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x (.y .leaf .leaf) .leaf) .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test022_split8 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxLo (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (Box.span 0 (68/1000)) := by
  refine ⟨(.w (.w (.x (.y .leaf .leaf) .leaf) .leaf) (.x .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test022_split9 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) (.y .leaf .leaf)) .leaf), ?_⟩
  decide +kernel

private theorem test022_split10 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxHi (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test022_split11 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.y .leaf .leaf) .leaf), ?_⟩
  decide +kernel

private theorem test022_split12 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.w .leaf .leaf) .leaf) (.w (.x (.y .leaf .leaf) .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test022_split13 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxLo (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.x (.w (.y .leaf .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test022_split14 : Covered (BoxLo (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w .leaf .leaf) (.w .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test022_split15 : Covered (BoxHi (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))))) (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxLo (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.y (.w .leaf .leaf) (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test022_split16 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))))) (BoxHi (BoxLo (Box.span 0 (68/1000)))) := by
  refine ⟨(.w (.x (.y .leaf .leaf) .leaf) (.y .leaf .leaf)), ?_⟩
  decide +kernel

private theorem test022_split17 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000)))))) (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (BoxLo (Box.span 0 (68/1000))) := by
  refine ⟨(.y (.w (.x (.y .leaf .leaf) .leaf) .leaf) (.w (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

private theorem test022_split18 : Covered (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxHi (BoxHi (BoxHi (Box.span (-45/1000) (23/100))))) (BoxHi (Box.span 0 (68/1000))) := by
  refine ⟨(.w (.x (.y (.y .leaf .leaf) (.y .leaf .leaf)) .leaf) (.y (.y .leaf .leaf) .leaf)), ?_⟩
  decide +kernel

theorem cert022 : Covered (BoxLo (BoxLo (BoxHi (Box.span (29/100) (625/1000))))) (BoxHi (BoxHi (Box.span (-45/1000) (23/100)))) (Box.span 0 (68/1000)) :=
  (joinY (joinX (joinY (joinW (joinY test022_split0 test022_split1) test022_split2) (joinW (joinX (joinY test022_split3 test022_split4) test022_split5) test022_split6)) (joinY test022_split7 test022_split8)) (joinW (joinX (joinY (joinX (joinW (joinY test022_split9 test022_split10) test022_split11) test022_split12) (joinW (joinX (joinY test022_split13 test022_split14) test022_split15) test022_split16)) test022_split17) test022_split18))
#print axioms cert022
end Colouring.Continuum.Residual.Localize.Joint
