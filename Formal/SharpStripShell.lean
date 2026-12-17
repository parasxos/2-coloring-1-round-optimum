module

public import SharpStripMissing

@[expose] public section


/-! A07. A lower price for a missing central bit and an upper price
for a remaining exterior bit. The two missing-column functions use
the last argument to distinguish charged and uncharged omissions. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Strip
open ZPlateau
open Collapse (Bounded)

abbrev band (g : Rule) := Ioo (lowerCut (flipOuter g)) (lowerCut g)
def μ (g : Rule) := exc (flipOuter g)
def cutoff (g : Rule) (w : I → ℝ) (z ξ : I) : ℝ :=
  {p : I × I | 1-(p.1:ℝ) < t g-μ g p.2+w p.2}.indicator 1 (z,ξ)
def C (g : Rule) (w : I → ℝ) (z : I) := ∫ ξ in band g, cutoff g w z ξ
def Z (g : Rule) := C g 0
def mid (g : Rule) (z : I) := 1-2*q g+Z g z
def last (g : Rule) (w : I → ℝ) (z : I) := 1-2*q g+exc g z+C g w z

def IGain (g : Rule) (l : I) :=
  ∫ y in J g l, ∫ z in J g l, incomingTrace g l (y,z)*
    (u g-col (lowerCut g) (σ l) (centralTrace g l) y)
def KGain (g : Rule) (l : I) (w : I → ℝ) :=
  ∫ y in J g l, ∫ z in J g l, outgoingTrace g l (z,y)*
    (last g w z-row (lowerCut g) (σ l) (centralTrace g l) y)
def OLoss (g : Rule) (l : I) :=
  ∫ y in J g l, ∫ z in J g l, (1-centralTrace g l (y,z))*mid g y

structure Shell (f g : Rule) (l : I) (w₀ w₁ : I → ℝ) : Prop where
  base : Bounded w₀
  paid : Bounded w₁
  range : ∀ᵐ ξ, ξ ∈ band g →
    0 ≤ w₀ ξ ∧ 0 ≤ w₁ ξ ∧ w₀ ξ ≤ vm f ∧ w₀ ξ+w₁ ξ ≤ q g-t g
  profit : (t g-l)*(∫ ξ in band g, w₁ ξ) < IGain g l + KGain g l (w₀+w₁) - OLoss g l

end Colouring.Continuum.Strip
