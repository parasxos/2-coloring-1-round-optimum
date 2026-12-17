module

public import TreeWeightedTests
public import TreeWeightedPremium
public import StrictPlateauLayer
public import SharpProjectionTail

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip
variable {f : Rule} {r : I}



/-! W11 and W13. The upper ordered trial keeps both exterior charges
and the actual product term. The lower trial adds the interface premium. -/

def pairValue (f:Rule) (r:I) (p:I×I) :=
    (1-(r:ℝ))*((inDeg f p:ℝ)+(outDeg f p:ℝ))-(inDeg f p:ℝ)*(outDeg f p:ℝ) -
    (∫ x, bits f (x,p)*(inDeg f (x,p.1):ℝ)) - (∫ y, bits f (p.1,p.2,y)*(outDeg f (p.2,y):ℝ))

def HighTest (f:Rule) (r:I) : Prop :=
  ∀ᵐ p:I×I, lowerCut f<p.1 → lowerCut (flipOuter f)<p.1 →
    lowerCut f<p.2 → lowerCut (flipOuter f)<p.2 →
    (1-(r:ℝ))*(1-t f) - (∫ y in Ioi (lowerCut (flipOuter f)),(outDeg f (p.2,y):ℝ)) ≤
    pairValue f r p

def LowTest (f:Rule) (r:I) (π:ℝ) : Prop :=
  ∀ᵐ p:I×I, p.1<lowerCut f → lowerCut f<p.2 → 0<(outDeg f p:ℝ) →
    (1-(r:ℝ)) - (∫ x, (inDeg f (x,p.1):ℝ)) + π ≤ pairValue f r p

end Colouring.Continuum.WeightedLayer
