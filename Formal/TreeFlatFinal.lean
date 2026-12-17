module

public import TreeFlatBridge
public import StrictPairedFinal

@[expose] public section


/-! A16. The long prefix forces the remaining low area to vanish. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Strip

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

theorem prefix_zero (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
    (c : Prefix f g h l p) (hd : q g-t g ≤ 0.08)
    (hl : t g-max (q g-t g) (u g/8+2*(q g-t g)/5) ≤ (l:ℝ)) (hl' : (l:ℝ)<t g) :
    area f=0 :=
  zero_from_deletion a b c hd hl hl' (deletion a b c hl')

#print axioms prefix_zero
end Colouring.Continuum.OneFlat
