module

public import StrictResidualFinal

@[expose] public section


/-! R11. Score and mass primitives for the complemented matching interval. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
open ZPlateau Strip Large
open Hessian (N D)
open scoped Topology
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) {n:ℕ} (c : Frame f g h l p n)


def iprim (t d u x:ℝ) :=
  (1-2*t)*(x-t)^3/3-d*(x-(1-t))^3/3-(d*u)*(x-(1-t))^2/2

def imass (d e y:ℝ) := y^3/3+d*y^2/2+(d*e/2-e^2/3-d^2)*y

def iscore (q t u e l κ:ℝ) :=
  let d := q-t
  (3+κ)/8-(t*(1-t^2)-t^2*(1-t)^2+t*(1-t)^3+t^2*d*u) -
    l*e*(u*d/2-u*e/3)-(iprim t d u 1-iprim t d u (1-l))

def ivol (q t u e l:ℝ) :=
  let d := q-t
  (1-t)^3-((1-u*t*q+u*e*(d-e))/2-t*(1-t*q)-t*d*(1-q))-
    (imass d e (1-t)-imass d e (1-t-l))

def intervalGap (q t u e l κ:ℝ) :=
  iscore q t u e l κ + (t-l)*ivol q t u e l - (3+κ)/8*(1-t-l)^4

include a b c
theorem interval_score :
    score g g (σ l) = iscore (q g) (t g) (u g) (bCut f) (l:ℝ) Sharp.κ₀ := by
  have he := lower a b c.blocks
  rw [pure_total a b c.blocks,baseline_integral f g (σ l).2.2,c.pure,
    show ((1:I):ℝ)=1 from rfl,unitInterval.coe_symm_eq] at he
  unfold prim at he
  rw [c.pure,show (edge g:ℝ) = 1-t g from rfl] at he
  unfold iscore iprim
  linarith only [he,show (edge g:ℝ) = 1-t g from rfl]

#print axioms interval_score


end Colouring.Continuum.Residual
