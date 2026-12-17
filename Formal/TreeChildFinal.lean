module

public import TreeChildLimit
public import TreeChildTotals
public import SharpSupportConstant

@[expose] public section


/-! W03 and the repetition in W04. The first- and last-position
lengths attain the corresponding full-column and full-row lengths
throughout the supported interval, up to a null set. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms
open ZPlateau Strip Large
variable {f g h : Rule} {e X s m l : I} {p : Blocks} {n : ℕ} {r : ℝ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n) (u : Phase g h l r)

include a b c u
theorem levels : ∀ᵐ x:I,x∈H g l r → P₀ g l x=cols g l ∧ kLength g l x=rows g l := by
  obtain ⟨w,hw,hl⟩ := c.blocks.blocks.last
  have hw' : σ l < w := by
    change 1-(l:ℝ)<(w:ℝ)
    linarith only [hw,show 0<bCut f from a.active.bpos]
  let v : I := ⟨r,u.pos.le,u.size.trans ((sub_le_self _ (lowerCut g).2.1).trans (σ l).2.2)⟩
  have ht := turn (v:=v) u.size
  have hh := board a b c u ht hw' hl
  obtain ⟨P,T,he⟩ := constant a b c u (v:=v) rfl hw' fun _ _ h' =>
    reflected_bound hh h' ht.mp.measurable
  obtain ⟨rfl,rfl⟩ := limit_values a b c u he
  exact he

#print axioms levels
end Colouring.Continuum.Residual.Arms
