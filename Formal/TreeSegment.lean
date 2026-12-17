module

public import TreeWeightedPairTrial
public import SharpChildSecond
public import StrictReachFinal
public import SharpChildOrient

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.WeightedLayer
open ZPlateau Strip

/-- W13. Terminal data before identifying the projections. -/
structure Segment (f:Rule) (r:I) (δ Q:ℝ) : Prop where
  meas : Measurable f
  alt : Alternating f
  response : OneAtTies (1-(r:ℝ)) f
  stem : Stem f r
  stem' : Stem (flipOuter f) r
  pos : 0<r
  left : r<lowerCut f
  right : r<lowerCut (flipOuter f)
  nonempty : volume {p|threshold f p=1}≠0
  cut : q f≤upperCut f
  cut' : t f≤upperCut (flipOuter f)
  large : t f-r<plateauLength f
  gap : plateauLength (flipOuter f)≤δ
  short : δ<q f-r
  cap : q f≤Q
  room : Q<1-δ
  room' : t f<1-δ
  low : ∀ᵐ x:I,x<lowerCut f → (upperTrace f x:ℝ)≤Q
  low' : ∀ᵐ x:I,x<lowerCut (flipOuter f) → (upperTrace (flipOuter f) x:ℝ)≤1-δ
  edge : ∀ᵐ p:I×I,p.1<lowerCut f → plateauCut (flipOuter f)<(p.2:ℝ) →
    threshold f p=upperTrace f p.1
  edge' : ∀ᵐ y:I,plateauCut (flipOuter f)<(y:ℝ) →
    1-inverseTrace (flipOuter f) y≤δ

end Colouring.Continuum.WeightedLayer
