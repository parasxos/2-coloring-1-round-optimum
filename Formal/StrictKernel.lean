module

public import StrictTerminalFinal
public import TreeHessian
public import TreeCollapse

@[expose] public section


/-! The two-rank kernel of the Hessian at zero tilt. The external
mass multiplier contributes the three single-position means. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

def D (f : Rule) (x y : I) : ℝ := outDeg f (x,y)
def N (f : Rule) (x y : I) : ℝ := inDeg f (x,y)
def W (f : Rule) (x y z : I) := bits f (x,y,z)
def charge (f : Rule) (x y : I) := ∫ z, W f x y z * D f y z
def K (f : Rule) (x y : I) := D f x y + N f x y - D f x y * N f x y -
    charge f x y - charge (flipOuter f) y x
def Z (f : Rule) (x y : I) := ∫ z, W f x z y * (1 - N f x z - D f z y)
def outer (f : Rule) (x y : I) := ∫ z : I × I, W f x z.1 z.2 * W f z.1 z.2 y
def F₂ (f : Rule) (x y : I) := K f x y + Z f x y - outer f x y
def m₁ (f : Rule) (x : I) := (∫ z, D f x z) + (∫ z, N f z x) + (∫ z, D f z x)
def value (f : Rule) := Tree.M (event f) - Tree.J (event f)
def kernel (f : Rule) (x y : I) := F₂ f x y + F₂ f y x + m₁ f x + m₁ f y - 12 * value f

end Colouring.Continuum.Hessian
