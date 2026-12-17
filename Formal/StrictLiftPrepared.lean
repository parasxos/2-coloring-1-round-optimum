module

public import StrictLiftFee

@[expose] public section


/-! W11–W18. The exact selected pair area and row length under endpoint perturbations. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Lift
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)

open Hessian (W W_false W_true)
variable {v:I→ℝ} {S T₁ T₂:Set I} {V:Pair→ℝ} {F:T→ℝ}

open Colouring.Tree (weight)
open WeightedLayer (selected)

structure Prepared (f:Rule) (v:I→ℝ) (τ R:ℝ) : Prop where
  bound : Bounded v
  total : (∫ x,v x)=τ+2
  low : mass v (Iio (lowerCut f))=τ+1
  first : Hessian.avg v (prem f)=τ*(1-q f)+1-R
  second : fee f v=τ+1

variable {τ R:ℝ} (hd:Prepared (residual g l) v τ R)
def shrink (g:Rule) (l:I) (v:I→ℝ) := fun x=>v x/Strip.L g l
lemma shrink_bd (g:Rule) (l:I) (hv:Bounded v) : Bounded (shrink g l v) := by
  unfold shrink
  simp only [div_eq_mul_inv]
  exact hv.mul (Bounded.const _)

include a c
lemma weight_pull (τ μ x:ℝ) (v:I→ℝ) :
    ∀ᵐ z,weight (adjusted g l τ μ v) x (ι g l z)=weight (shrink g l v) x z := by
  filter_upwards [child_rate a c v τ μ] with z hz
  rw [weight,weight,hz,shrink]

include b hd
lemma moved_cut (μ x:ℝ) :
    mass (weight (adjusted g l τ μ v) x) (leftSet g l)=β g l+(τ+1)*x := by
  have hp:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  have he:mass (shrink g l v) (Iio (lowerCut (residual g l)))=(τ+1)/Strip.L g l := by
    rw [←hd.low,mass,mass,←integral_div]; rfl
  rw [limit_convert a b c (wt_bd (patch_bd hd.bound ..) _) (weight_pull a c τ μ x v),
    mass_shift (shrink_bd g l hd.bound),massIio,he,←(Swap.cuts a b c (regime a b c)).1,q]
  field_simp

lemma moved_area (μ x:ℝ) :
    box (weight (adjusted g l τ μ v) x) (J g l) (J g l) (incomingTrace g l) =
      U g l+(τ*(Strip.L g l-β g l)+Strip.L g l)*x+(τ+1)*x^2-x*(Strip.L g l*R) := by
  have hp:0<Strip.L g l:=sub_pos.mpr (child_gap a c.blocks).1
  have hf:=residual_meas (child_gap a c.blocks).1 a.flat.meas
  have he:weight (shrink g l v) x=weight v (x/Strip.L g l) := by
    funext y
    rw [weight,weight,shrink]; ring
  rw [fee_convert a b c (wt_bd (patch_bd hd.bound ..) _) (weight_pull a c τ μ x v),
    he,fee_shift hf hd.bound,hd.first,hd.second,
    ←(Swap.cuts a b c (regime a b c)).1,(Swap.areas a b c (regime a b c)).1]
  field_simp
  ring

#print axioms moved_area
#print axioms moved_cut

end Colouring.Continuum.Residual.Arms.Lift
