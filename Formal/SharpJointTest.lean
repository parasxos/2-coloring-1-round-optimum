module

public import SharpJointTrial
public import SharpLiftHits

@[expose] public section


/-! W16. The two positive mixed coefficients are stated on the
normalized child. The parent comparison is in the original coordinates. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer

def testX (g k:Rule) (l r:I) (rev:Bool) :=
  q k-r+q k-plateauLength (flipOuter k)-2*WeightedLayer.total k/(1+(r:ℝ)-q k-t k)+
    (if rev then Large.gap g/Strip.L g l+0.4*(r:ℝ) else 0)

def testY (g k:Rule) (l r:I) (rev:Bool) (P:ℝ) :=
  t k-r+t k-P+(if rev then 0 else Large.gap g/Strip.L g l+0.4*(r:ℝ))

structure Test (f g k:Rule) (l r:I) (rev:Bool) (P:ℝ) : Prop where
  width : ∀ᵐ w:I,lowerCut k<w → tailWidth k w≤P
  gap : ShortGap k r
  ready : Ready k r
  positive : 0<testX g k l r rev ∧ 0<testY g k l r rev P
  discrim :
    Lift.energy (1/u g) (u g) (Large.gap g) (Strip.L g l) (bCut f) (β g l)
      (Strip.L g l*q k) (Strip.L g l*t k) (Strip.L g l*plateauLength (flipOuter k))
      (A₀ g l) ((Strip.L g l)^2*WeightedLayer.total k) ((Strip.L g l)^2*WeightedLayer.total (flipOuter k))
      (Cubic.Q (1/u g) (Large.gap g/u g) (bCut f/u g)) <
        (Strip.L g l)^2*testX g k l r rev*testY g k l r rev P

end Colouring.Continuum.Residual.Arms.Swap
