module

public import StrictSupportTrace
public import TreeEulerLowPin

@[expose] public section


/-! W02. The necessary scalar support tests force a strict gap on both missing borders. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


structure Border (g:Rule) (l:I) : Prop where
  left : ∀ᵐ y:I,y∈leftSet g l → height g l+Large.gap g<nA g l y
  right : ∀ᵐ x:I,x∈rightSet g l → height g l+Large.gap g<M g l x
  alpha : height g l+Large.gap g<α g l
  beta : 2*(height g l+Large.gap g)<β g l

include a b c
theorem border_of (hs:0.16*Large.gap g^2 ≤ bCut f*(Large.gap g-bCut f))
    (hβ:2*(height g l+Large.gap g)<β g l) (hα:height g l+Large.gap g<α g l)
    (hl:Large.gap g*(W₀ g l 0.16/j₀ g l) < height g l*i₀ g l*(i₀ g l-Large.gap g))
    (hr:Large.gap g*(W₀ g l 0.16/i₀ g l) < j₀ g l*(height g l*j₀ g l-Large.gap g^2)) :
    Border g l := by
  refine ⟨?_,?_,hα,hβ⟩
  · have hb : B₀ g l ≤ W₀ g l 0.16/j₀ g l :=
      (le_div_iff₀ (j_pos c)).mpr (by rw [mul_comm];exact B_budget a b c hs hα.le)
    filter_upwards [obstruction_left a b c] with y hy hx
    by_contra! h
    have hc : i₀ g l-Large.gap g ≤ α g l-nA g l y := by unfold i₀;linarith only [h]
    linarith only [mul_le_mul_of_nonneg_left hc (mul_pos c.pos (i_pos c)).le,hy hx,
      mul_le_mul_of_nonneg_right (show nA g l y-height g l≤Large.gap g by linarith only [h])
        (B_nn a b c),mul_le_mul_of_nonneg_left hb (d_pos a c).le,hl]
  have ha : A₀ g l ≤ W₀ g l 0.16/i₀ g l :=
    (le_div_iff₀ (i_pos c)).mpr (by rw [mul_comm];exact A_budget a b c hs hα.le)
  filter_upwards [obstruction_right a b c,right_pair_cost a b c,right_arm a b c] with x hx he h₁ hy
  exact obstruct (d_pos a c) (A_nn a b c) (h₁ hy).1 (j_pos c) rfl (he hy.1) (hx hy)
    ((mul_le_mul_of_nonneg_left ha (d_pos a c).le).trans_lt hr)

#print axioms border_of


end Colouring.Continuum.Residual.Arms
