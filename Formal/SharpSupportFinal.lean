module

public import SharpSupportScale
public import SharpSupportActual
public import SharpSupportCovered

@[expose] public section


/-! W02 and the transition to W04. Apply the checked support
partition, using only the first Euler upper bound. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual
namespace Support
open Colouring.Dyadic
theorem Valid.signs {z h i j:ℝ} (a : Valid z h i j) : Conclusion z h i j := by
  obtain ⟨c,hc⟩ := certified
  have hz : (Box.span 0 (96/1000)).Holds z :=
    Box.zero_holds.span (ratio (n:=96) (d:=1000) (x:=0.096) (by norm_num)) a.zp.le a.zcap
  have hh : (Box.span (68/1000) (125/1000)).Holds h :=
    (ratio (n:=68) (d:=1000) (x:=0.068) (by norm_num)).span
      (ratio (n:=125) (d:=1000) (x:=0.125) (by norm_num)) a.hp a.hcap
  have hj : (Box.span 0 1).Holds j :=
    Box.zero_holds.span Box.one_holds a.jpos.le (by linarith only [a.total,a.ip,a.hpos,a.zp])
  exact a.verify_sound hz hh hj hc
end Support

namespace Mark
open ZPlateau Strip Large Arms
open Collapse (Bounded)
open Hessian (W W_false W_true N D)
variable {f g h : Rule} {e X s m l i j x y : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

include a b c
theorem border_test :
    Support.Margins (u g) (Large.gap g) (height g l) (α g l) (β g l) :=
  Support.scale (upos a.term.sel) c.left c.right (valid a b c) (valid a b c).signs.1

#print axioms border_test
end Mark
end Colouring.Continuum.Residual
