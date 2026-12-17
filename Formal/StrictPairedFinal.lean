module

public import StrictPairedExcess

@[expose] public section


/-! A15. The exact deletion inequality (26) with no assumption about the retained rule being optimal. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip Large Colouring.Tree
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


include a b c
set_option maxHeartbeats 1500000 in
theorem deletion (hl : (l:ℝ)<t g) :
    let w := (q g+t g)/2
    let D := q g-t g
    let E := area f/ZPlateau.u g
    let C := 3-4*(l:ℝ)+2*(l:ℝ)^2
    w-l/3-C*w^2+C*(bCut f-D/2)^2+bCut f/(l:ℝ)*(D/2-2*bCut f/3)+
      E*(C*(t g+bCut f)-1/2-bCut f/(2*(l:ℝ))) ≤ 0 := by
  dsimp only
  have hp : 0<(l:ℝ) := lt_of_lt_of_le (show 0<(bRank f:ℝ) from a.active.bpos) c.size
  have hu := upos a.term.sel
  apply nonpos_of_mul_nonpos_right _ (mul_pos hu (pow_pos hp 2))
  refine le_trans (le_of_eq ?_) (paired_signed a b c hl)
  rw [paired_kappa a b]
  have hv : (edge g:ℝ) = 1-t g := rfl
  unfold prim residual lowTerm
  rw [hv]
  field_simp
  unfold ZPlateau.u
  ring

#print axioms deletion

end Colouring.Continuum.OneFlat
