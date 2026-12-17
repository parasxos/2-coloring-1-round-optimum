module

public import SharpEulerHigh
public import SharpEulerShift
public import TreeEulerFinal

@[expose] public section


/-! R10 through R12. The Euler identity and the displacement
estimate force a strict lower bound whenever a stopping prefix lies
outside the small-gap, positive-height range. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


abbrev meanDefect (g:Rule) (l:I) := Arms.avg g l (R g l)
def upperPrice (g:Rule) (l:I) : ℝ :=
  Large.gap g*((height g l+Large.gap g)*β g l*(u g+height g l-β g l+2*Large.gap g)+
    Euler.rawCost (u g) (Large.gap g) (height g l) (α g l) (β g l) (Arms.E g l) (meanDefect g l))

def budget (g:Rule) (l:I) (S:ℝ) : Prop :=
  (α g l-height g l)*β g l*meanDefect g l+
    Euler.rawD (u g) (Large.gap g) (height g l) (α g l) (β g l) S*Arms.E g l ≤
    Euler.rawW (u g) (Large.gap g) (height g l) (α g l) (β g l) S

include a c
lemma means : 0 ≤ meanDefect g l ∧ 0 ≤ Arms.E g l := by
  refine ⟨div_nonneg (integral_nonneg (fun _ => R_nn ..)) (width_p a c).le,?_⟩
  rw [←slack a c]
  exact setIntegral_nonneg (H_meas ..) fun _ hx => sub_nonneg.mpr (nA_le a hx.1)

include b
theorem price_gap (hr : height g l ≤ 0.068*u g ∨ 0.096*u g ≤ Large.gap g) :
    height g l+Large.gap g ≤ α g l ∧ 2*Large.gap g ≤ β g l ∧
    ∃ S:ℝ, Euler.Region (Large.gap g/u g) (height g l/u g) S ∧
      S*(Large.gap g)^2 ≤ bCut f*(Large.gap g-bCut f) ∧
      (budget g l S → upperPrice g l < interface g h l) := by
  obtain ⟨S,hS,he,ha,hd,hq,hc⟩ := price_test a b c hr
  refine ⟨ha,hd,S,hS,he,?_⟩
  intro hw
  have hp := upos a.term.sel
  have hh : height g l/u g ≤ 1/8 := (div_le_iff₀ hp).mpr (by linarith only [c.slight])
  have hl := (cubic_inputs a b c).raw_displacement (β g l) hp hh hq
  rw [mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne'] at hl
  have hn := hc _ _ (means a c).2 (means a c).1 hw
  rw [upperPrice,euler_exact a b c,mul_assoc (Large.gap g) ((u g)^3)]
  exact mul_lt_mul_of_pos_left ((add_lt_add_right hn _).trans_le hl) (gap_p a)

#print axioms price_gap
end Colouring.Continuum.Residual.Mark
