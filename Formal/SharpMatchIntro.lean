module

public import SharpMatchStep
public import SharpMatchScore
public import StrictLiftState

@[expose] public section


/-! W17 and K02 in central length units, directly on the retained score. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)


abbrev matchK (g:Rule) (l:I) := 1-leftWidth g l-rightWidth g l
abbrev matchD (g:Rule) (l:I) := rightWidth g l+z g-leftWidth g l
abbrev matchX (g:Rule) (l:I) := (matchK g l*(1/u g)-(1-z g))/2
abbrev matchF (g:Rule) (l:I) := leftWidth g l-z g
abbrev matchQ (f g:Rule) := Cubic.Q (1/u g) (z g) (eCost f g)

include a b c
theorem md_lower : Localize.Match.floor (matchK g l) (matchD g l) (mid g l) (z g)
    (1/u g) (matchQ f g) (costA g l) (leftWidth g l) ≤ md g h l := by
  rw [md_eq a b c]
  exact Localize.Match.floor_le (parameters a b c) _

theorem no_large_b_of (hp:0<r) (hr:Strip.L g l*(r:ℝ)=cRank g l) (v:forwardCaps g l)
    (hx:∀ᵐ x:I,x∈Lift.short (residual g l) r →
      WeightedLayer.rise (residual g l) x=0 ∧ WeightedLayer.rise (flipOuter (residual g l)) x=0)
    (trial:matchF g l≤projR g l →
      (∀ᵐ x:I,x<lowerCut (flipOuter (residual g l)) →
        WeightedLayer.rise (residual g l) x=0 ∧ WeightedLayer.rise (flipOuter (residual g l)) x=0) →
      matchF g l<rightWidth g l →
      md g h l ≤ Localize.Match.endBound (1-z g) (matchF g l) (rightWidth g l)
      (costA g l) (projR g l) Sharp.κ₀ ((1-z g-rightWidth g l-projL g l)*
        (leftWidth g l+y g l+z g*(y g l+z g)/matchF g l+projR g l-matchF g l))) :
    plateauLength (flipOuter (residual g l))<t (residual g l)-r := by
  by_contra! h
  have hw:=forward_scale a b c hp hr
  have hb:matchF g l≤projR g l := hw.left'.symm.trans_le (mul_le_mul_of_nonneg_left h hw.dp.le)
  have he:matchF g l<rightWidth g l:=by linarith only [v.thin,hb]
  have hs:=trial hb (hx.mono fun x h₁ ht => h₁ ⟨ht,by
    linarith only [h,show (x:ℝ)<t (residual g l) from ht]⟩) he
  refine (Localize.Match.step (parameters a b c) (floor_exact a b c)
    hb (x:=1-z g-rightWidth g l-projL g l) ?_ ?_ v.thin).not_ge ((md_lower a b c).trans hs)
  · have hh:=v.shift.cost
    unfold K at hh
    linarith only [hh]
  have hh:=v.shift.low
  unfold K at hh
  linarith only [hh]

#print axioms md_lower
#print axioms no_large_b_of
end Colouring.Continuum.Residual.Arms.Swap
