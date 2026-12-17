module

public import SharpSupportBox

@[expose] public section


/-! W02 and W04. The kernel evaluates all 92 leaves in this closed box. -/
namespace Colouring.Continuum.Residual.Support
open Colouring.Dyadic
open Colouring.Sharp.Cover (BoxLo BoxHi)

set_option maxHeartbeats 16000000
set_option maxRecDepth 8192

private theorem test071_split0 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test071_split1 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test071_split2 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxLo (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test071_split3 : Covered (BoxLo (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) := by
  refine ⟨(.w (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.w (.leaf .early) (.leaf .early)))) (.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.leaf .early)) (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

private theorem test071_split4 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxLo (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.leaf .early) (.leaf .early)) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early)))) (.x (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))) (.w (.leaf .early) (.y (.leaf .early) (.leaf .early))))), ?_⟩
  decide +kernel

private theorem test071_split5 : Covered (BoxHi (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000)))))) (BoxHi (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000)))))) (BoxHi (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1))))))) := by
  refine ⟨(.y (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.leaf .early)) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early))))) (.x (.w (.y (.leaf .early) (.leaf .early)) (.y (.leaf .early) (.leaf .early))) (.w (.y (.leaf .early) (.x (.leaf .early) (.leaf .early))) (.y (.x (.leaf .early) (.leaf .early)) (.x (.leaf .early) (.leaf .early)))))), ?_⟩
  decide +kernel

theorem cert071 : Covered (BoxLo (BoxLo (BoxHi (Box.span 0 (96/1000))))) (BoxLo (BoxLo (BoxLo (Box.span (68/1000) (125/1000))))) (BoxLo (BoxLo (BoxHi (BoxHi (BoxLo (Box.span 0 1)))))) :=
  (joinY (joinX test071_split0 (joinW test071_split1 test071_split2)) (joinX test071_split3 (joinW test071_split4 test071_split5)))

#print axioms cert071
end Colouring.Continuum.Residual.Support
