module

public import StrictCrossRestrict
public import LargeSupport

@[expose] public section


/-! R04. A crossed block would place an inadmissibly small upper bound on the actual winning score. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable {d:I} {k:Rule}
include a b c
theorem no_equal_prefix (hd : q g - t g ≤ 0.08) (ha : area f=0) (hl : (l:ℝ)≤t g) :
    (l:ℝ)<t g := by
  refine lt_of_le_of_ne hl fun hh => ?_
  apply no_cross a b c hd ha hl (y:=0)
  rw [show σ l = edge g from congrArg unitInterval.symm (Subtype.ext hh),hh]
  simpa only [sub_self,add_zero,add_sub_cancel_right] using match_scale a.term.sel

theorem before_of (hd : q g - t g ≤ 0.08) (ha : area f=0) (hl : (l:ℝ)≤t g)
    (ht : lowerCut g≤d) (hk : Measurable k) (hm : score g g (σ l) ≤ score g k (σ l))
    (he : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → k v = true)
    (hs : piece g k (σ l) \ piece g k d =ᵐ[volume] midSet g d (σ l) ∪ endSet g d (σ l))
    (h₀ : score g k (edge g) ≤ (3+Sharp.κ₀)/8 * (1-2*t g)^4) :
    edge g < d := by
  by_contra! hh
  have hr : edge g ≤ σ l := unitInterval.symm_le_symm.mpr hl
  have hv := partial_gain a b ha ht hh hr hk he hs
  apply no_cross a b c hd ha hl (y:=(edge g:ℝ)-d)
  rw [show t g-(l:ℝ)+((edge g:ℝ)-d) = (σ l:ℝ)-d by
    change t g-(l:ℝ)+(1-t g-d)=1-(l:ℝ)-d
    ring]
  linarith only [hv,h₀,hm]

#print axioms no_equal_prefix
#print axioms before_of


end Colouring.Continuum.CrossStrip
