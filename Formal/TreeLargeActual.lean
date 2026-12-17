module

public import TreeLargePair
public import TreeLargeRows
public import TreeLargeIntegrated

@[expose] public section


/-! A13. All normalized support estimates apply to the actual prefix.
Its width dichotomy follows from the partition and optimality. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Large
open ZPlateau Scalar Strip

variable {f g h : Rule} {e X s m l : I} {p : Blocks}

abbrev AtPrefix (f : Rule) (l : I) := Actual (1/u f) ((q f-t f)/u f)
  (t f/u f) (area f/(u f)^2) (bCut f/u f) ((l:ℝ)/u f)

theorem normalized (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f)))
    (hd : 0.08 < q f-t f) (c : Prefix f g h l p) (hl : (l:ℝ) < t f)
    (hA : Integrated (t f/u f) ((q f-t f)/u f) (area f/(u f)^2) (bCut f/u f) ((l:ℝ)/u f)) :
    AtPrefix f l := by
  have hp := upos a.active.sel
  have hv : 0 < (l:ℝ) := a.active.bpos.trans_le c.size
  refine ⟨norm_inputs a b hd,div_pos hv hp,div_lt_div_of_pos_right hl hp,?_,hA⟩
  rcases c.width_cases a with he|⟨he,hw⟩
  · exact Or.inl (congrArg (· / u f) he)
  rw [OneFlat.zero b] at hw
  refine .inr ⟨?_,?_⟩
  · field_simp
    linarith only [he]
  field_simp
  linarith only [hw]

#print axioms normalized
end Colouring.Continuum.Large
