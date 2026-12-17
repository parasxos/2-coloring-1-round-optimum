module

public import StrictWeightedSections
public import TreeSegmentReady

@[expose] public section


/-! W17 and K02. The retained child score in central units. -/
open Set MeasureTheory Filter
open scoped unitInterval Classical Topology
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip

def md (g h:Rule) (l:I) := Arms.value h (smaller g l) (price g)/(u g)^4

end Colouring.Continuum.Residual.Arms.Swap
