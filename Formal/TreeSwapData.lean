module

public import StrictHingeEuler
public import TreeChildFinal

@[expose] public section


/-! R13 and W06. A marked type on the residual. Lowercase primed
decisions refer to the uncomplemented parent interface. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large Hessian
open Collapse (Bounded)

abbrev price (g : Rule) := u g-Large.gap g

def missingIn (g h : Rule) (l : I) (v:Pair) :=
  ∫ z in J g l,1-W h z v.1 v.2
def missingOut (g h : Rule) (l : I) (v:Pair) :=
  ∫ z in J g l,1-W h v.1 v.2 z

def action (g h : Rule) (l x : I) :=
  ∫ v:Pair in J g l ×ˢ J g l,
    (1-W h x v.1 v.2)*(price g-missingOut g h l v) +
    (1-W h v.1 x v.2)*(price g-missingIn g h l (v.1,x)-missingOut g h l (x,v.2)) +
    (1-W h v.1 v.2 x)*(price g-missingIn g h l v)

namespace Swap
abbrev bandBit (g:Rule) (l:I) := (leftSet g l).indicator (1:I→ℝ)

structure Plan where
  L : Pair → ℝ
  C : Pair → ℝ
  R : Pair → ℝ
  X : I → ℝ
  Y : I → ℝ
  b : ℝ

def citizen (g h : Rule) (l x : I) : Plan :=
  ⟨fun v => 1-W h x v.1 v.2,fun v => 1-W h v.1 x v.2,fun v => 1-W h v.1 v.2 x,
    fun z => incomingTrace g l (x,z),fun z => incomingTrace g l (z,x),bandBit g l x⟩

def guest (g : Rule) (l : I) : Plan :=
  ⟨fun v => 1-outgoingTrace g l v,fun _ => 0,fun v => 1-incomingTrace g l v,
    fun _ => 0,bandBit g l,0⟩

structure Valid (g : Rule) (l : I) (p : Plan) : Prop where
  left : Stripe.Bit p.L
  center : Stripe.Bit p.C
  right : Stripe.Bit p.R
  xi : Bounded p.X
  yi : Bounded p.Y
  xb : ∀ i,p.X i=0 ∨ p.X i=1
  yb : ∀ i,p.Y i=0 ∨ p.Y i=1
  bit : p.b=0 ∨ p.b=1
  touches : ∀ᵐ v:Pair,v.1∈J g l → v.2∈J g l →
    (inDeg g v≤l → p.L v=1) ∧ (p.X v.2≠0 → p.C v=1) ∧ (p.Y v.2≠0 → p.R v=1)
  disjoint : ∀ᵐ i:I,i∈J g l → p.X i*bandBit g l i=0 ∧ p.Y i*p.b=0

def payoff (g h : Rule) (l : I) (p : Plan) :=
  ∫ v:Pair in J g l ×ˢ J g l,
    p.L v*(price g-missingOut g h l v) +
    p.C v*(price g-Strip.col (lowerCut g) (σ l) p.R v.1-Strip.row (lowerCut g) (σ l) p.L v.2) +
    p.R v*(price g-missingIn g h l v)

def bonus (g : Rule) (l : I) (p : Plan) :=
  Large.gap g*cRank g l*((∫ x in J g l,p.X x)+(∫ x in J g l,p.Y x))+
    (Large.gap g)^2*cRank g l*p.b

def bound (f g : Rule) (l : I) :=
  price g*(Strip.L g l)^2+u g*bCut f*(Large.gap g-bCut f)-Large.gap g*U g l-
    (Large.gap g)^2*β g l+Large.gap g*cRank g l*(Strip.L g l+Large.gap g)

end Swap
end Colouring.Continuum.Residual.Arms
