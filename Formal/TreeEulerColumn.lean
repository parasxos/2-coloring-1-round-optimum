module

public import TreeEulerTerms

@[expose] public section


/-! R10. A column pairs one residual rank with a single actual band
rank. The column integral keeps the raw band measure. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Mark
open ZPlateau Hessian Strip Large
open Collapse (Bounded)

def column (g h : Rule) (l : I) (p : Pair) :=
  (∫ i in Strip.J g l, (height g l+Large.gap g-incoming g h l (i,p.1))*W h i p.1 p.2) +
    2*(height g l+Large.gap g-incoming g h l p)*outX g h p

end Colouring.Continuum.Residual.Mark
