module

public import SharpChildCombined
public import SharpChildEndpoint
public import StrictCornerFinal

@[expose] public section


/-! W10 and W13. The two orientations retain the original width
payments and expose the corresponding numerical terminal test. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Residual.Arms.Swap
open ZPlateau Strip Large WeightedLayer Localize.Child
variable {f g h : Rule} {e X s m l r : I} {p : Blocks} {n : ℕ}
  (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
  (c : Frame f g h l p n)

abbrev forwardCaps (g:Rule) (l:I) :=
  let F:=leftWidth g l-z g
  let J:=rightWidth g l
  EndpointCaps (z g) (y g l+z g) F J (costA g l) (costB g l)
    (K (z g) F J-(projL g l-F)) (J-projR g l) (y g l) (z g*(y g l+z g))

abbrev reverseCaps (g:Rule) (l:I) :=
  let F:=rightWidth g l
  let J:=leftWidth g l-z g
  EndpointCaps (z g) (y g l+z g) F J (costB g l) (costA g l)
    (K (z g) F J-(projR g l-F)) (J-projL g l) (y g l*F/(F+z g)) 0

include a b c
theorem projected (hn:volume (Action.hiC (residual g l))≠0) : Projected f g h l := by
  obtain ⟨r,hp,hr,_⟩ := transport a b c
  exact project_stems a b c hp hr hn (stem_forward a b c hr) (stem_reverse a b c hr)

theorem cut_sum :
    q (residual g l)+t (residual g l)<1 := by
  have he := (parameters a b c).sum
  rw [mid] at he
  have hu := upos a.term.sel
  have hl : 0<Strip.L g l := sub_pos.mpr (child_gap a c.blocks).1
  obtain ⟨hq,ht⟩ := cuts a b c (regime a b c)
  apply lt_of_mul_lt_mul_left _ hl.le
  rw [mul_add,mul_one,hq,ht,height_id]
  unfold leftWidth rightWidth y z i₀ j₀ at he
  field_simp at he
  linarith only [he,c.pos]

#print axioms projected
#print axioms cut_sum
end Colouring.Continuum.Residual.Arms.Swap
