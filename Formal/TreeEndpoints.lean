module

public import TreeActive
public import TreeTrade
public import Initial
public import TreeHessian

@[expose] public section


/-! Two representatives of the same extremal score, with the same four cuts
and the same upper traces almost everywhere. The terminal representative
supports literal deletion of endpoint classes. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open ZPlateau

def endWeight (s : I) (x : I) : ℝ :=
  (Iio s).indicator (1 : I→ℝ) x + (Ioi (σ s)).indicator (1 : I→ℝ) x

def endGain (f : Rule) :=
  u f*(q f-bCut f) - (∫ x in Ioo (bRank f) (lowerCut f), width f x)

structure EndTrial (f g : Rule) (e X s m : I) : Prop where
  active : ActiveProjection f e X m
  term : Terminal g m
  init : Initial g s
  table : TradeTable g s m
  left : lowerCut g = lowerCut f
  right : lowerCut (flipOuter g) = lowerCut (flipOuter f)
  trace : ∀ᵐ i, upperTrace g i = upperTrace f i
  dual : ∀ᵐ i, upperTrace (flipOuter g) i = upperTrace (flipOuter f) i
  kappa : j g+H g = j f+H f
  sm : s ≤ σ m

structure Endpoint (f g : Rule) (e X s m : I) : Prop extends EndTrial f g e X s m where
  top : m = highRank (flipOuter f)
  low : bCut f < t f
  bound : 1 ≤ (t f+bCut f)*(3-4*(s:ℝ)+2*(s:ℝ)^2)
  crit : (∀ᵐ x, x < bRank f → upperTrace f x = lowerCut f) → upperCut f=q f
  small : (s:ℝ) = bCut f ∨ bCut f < 0.05
  quad : Tree.quadratic 1 (event g) (endWeight s) = (s:ℝ)^2 * (endGain f - 3*(j f+H f))

end Colouring.Continuum
