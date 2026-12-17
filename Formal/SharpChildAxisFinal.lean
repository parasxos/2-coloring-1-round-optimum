module

public import SharpChildAxisRaw

@[expose] public section


/-! W11. Under a null upper plateau, both upper tails vanish after
their respective cut. Consequently the nonnegative upper correction
must vanish, and the two ordered limits give the first axis equation. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

lemma axis_eq (f g h:Rule) (l:I) (hu:0<u g) :
    axisValue (1/u g) (z g) (y g l) (eCost f g) (leftWidth g l) (rightWidth g l)
      (costA g l) (costB g l)=(parent f g h l).slack := by
  unfold axisValue
  have hL : (1/u g-1-z g)/2-y g l=(l:ℝ)/u g := by
    rw [← parent_N (f:=f) (h:=h) (l:=l) hu]
    change ((parent f g h l).N-1-(parent f g h l).z)/2-(parent f g h l).h=_
    unfold Weighted.Parent.N Weighted.Parent.q Weighted.Parent.t
    change (1+((l:ℝ)/u g+y g l)+((l:ℝ)/u g+y g l+z g)-1-z g)/2-y g l=_
    ring
  rw [hL,second_normal]
  unfold Weighted.Parent.slack Weighted.Parent.A Weighted.Parent.v
    Weighted.Parent.a Weighted.Parent.c parent
  dsimp only
  unfold eCost leftWidth rightWidth costA costB y z U V i₀ j₀
  rw [show cols g l=u g+height g l-β g l by rw [β,height_id];ring,
    show Strip.rows g l=u g+height g l-α g l by rw [α,height_id];ring]
  field_simp
  ring

include a b c
theorem null_case (hn:volume (Action.hiC (residual g l))=0) :
    K₀ g l*(β g l-α g l)=A₀ g l-B₀ g l ∧
    β g l<α g l ∧ Large.gap g<0.02*u g := by
  obtain ⟨hl,hr,_⟩ := null_axes a b c hn
  have hu := upos a.term.sel
  obtain ⟨h₁,h₂,_⟩ := (parameters a b c).axis_bounds hl ((axis_eq f g h l hu).trans hr)
  rw [first_normal,second_normal] at h₁
  refine ⟨?_,(div_lt_div_iff_of_pos_right hu).mp h₁,(div_lt_iff₀ hu).mp h₂⟩
  unfold K₀ Euler.rawK
  unfold leftWidth rightWidth costA costB z i₀ j₀ at hl
  field_simp at hl
  linarith only [hl]

#print axioms null_case
end Colouring.Continuum.Residual.Arms.Swap
