module

public import SharpStripShell
public import StrictStripeGain
public import TreeStripInduction

@[expose] public section


/-! A07. Shell comparisons before passing to the residual limit.
Coordinates are in original ranks. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau Hessian
open Collapse (Bounded bbits)
variable {f g h : Rule} {e X s m l i y z : I} {p : Blocks}

structure Marker where
  left : Stripe.Table
  center : Stripe.Table
  right : Stripe.Table
  bl : Stripe.Bit left
  bc : Stripe.Bit center
  br : Stripe.Bit right

def mark (h : Rule) (hh : Measurable h) (i : I) : Marker :=
  ⟨Stripe.left h i,Stripe.center h i,Stripe.right h i,
    Stripe.left_bit hh i,Stripe.center_bit hh i,Stripe.right_bit hh i⟩

namespace Marker
variable (a : Marker)

def I₀ (a : Marker) : Stripe.Table := fun p => 1-a.left p
def O (a : Marker) : Stripe.Table := fun p => 1-a.center p
def K₀ (a : Marker) : Stripe.Table := fun p => 1-a.right p
def w (a : Marker) (g : Rule) (x : I) := ∫ z in band g, a.I₀ (x,z)
def w₁ (a : Marker) (f g : Rule) (x : I) :=
  ∫ z in band g, {z : I | t g+vm f < (z:ℝ)}.indicator (fun z => a.I₀ (x,z)) z
def iGain (a : Marker) (g : Rule) (l : I) :=
  ∫ y in J g l, ∫ z in J g l, a.I₀ (y,z)*(u g-col (lowerCut g) (σ l) a.O y)
def kGain (a : Marker) (g : Rule) (l : I) :=
  ∫ y in J g l, ∫ z in J g l, a.K₀ (z,y)*(last g (a.w g) z-row (lowerCut g) (σ l) a.O y)
def oLoss (a : Marker) (g : Rule) (l : I) :=
  ∫ y in J g l, ∫ z in J g l, a.center (y,z)*mid g y
def bill (a : Marker) (f g : Rule) (l : I) :=
  a.iGain g l + a.kGain g l - a.oLoss g l - (t g-l)*(∫ ξ in band g, a.w₁ f g ξ)
def value (a : Marker) (h : Rule) := Stripe.score h a.left a.center a.right

lemma Ib : Bounded a.I₀ := Bounded.one.sub a.bl.bd
lemma Ob : Bounded a.O := Bounded.one.sub a.bc.bd
lemma Kb : Bounded a.K₀ := Bounded.one.sub a.br.bd

end Marker
end Colouring.Continuum.Strip
