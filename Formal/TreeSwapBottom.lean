module

public import TreeSwapTrial

@[expose] public section


open Set MeasureTheory Filter
open scoped unitInterval Classical
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large Hessian
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l w : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
variable {A B:Tables} {T:Plan}

include a b c d
theorem no_column : ∀ᵐ x:I,x∈leftSet g l → (∫ i in J g l,incomingTrace g l (i,x))=0 := by
  filter_upwards [ae_rev (in_region a b c d)] with x he hx
  apply integral_eq_zero_of_ae
  rw [EventuallyEq,ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [he] with i hi hv
  exact indicator_of_notMem (show (i,x)∉{v |inDeg g v≤l} from fun h => (hi hv hx.1 h).2 hx) _

end Colouring.Continuum.Residual.Arms.Swap

namespace Colouring.Continuum.Residual.Arms
open Swap ZPlateau Strip Large
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (d : Regime g h l)
include a b c d
theorem bottom_action :
    ∀ᵐ x:I,x∈initial g l → action g h l x =
      price g*Strip.L g l^2+u g*bCut f*(Large.gap g-bCut f)-Large.gap g*(U g l-height g l*β g l) := by
  filter_upwards [resident a b c d,d.levels,no_column a b c d] with x hx hd hy hm
  have he := hx hm.1
  have h₀ := d.phase.sb hm
  have hu : (∫ i in J g l,incomingTrace g l (x,i))=cols g l := (hd hm).1
  simp only [Swap.bonus,citizen] at he
  rw [hu,hy h₀,bandBit,indicator_of_mem h₀,Pi.one_apply,Swap.bound,cRank] at he
  rw [eq_sub_of_add_eq he,β]
  ring

#print axioms bottom_action
end Colouring.Continuum.Residual.Arms
