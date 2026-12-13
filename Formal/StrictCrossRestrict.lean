import StrictCrossGain

/-! R04. A crossing pure strip retains exactly the same two actions on the matched cube. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.CrossStrip
open ZPlateau Hessian Strip Large
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable {d : I} {k : Rule}

include a
lemma cut_single (hd : lowerCut g≤d) (hd' : d≤edge g) (hr : edge g≤r)
    (hs : piece g k r \ piece g k d =ᵐ[volume] midSet g d r ∪ endSet g d r) :
    piece g k (edge g) \ piece g k d =ᵐ[volume] midSet g d (edge g) ∪ endSet g d (edge g) := by
  have he := a.term.sel.orient.trans hd
  filter_upwards [hs] with v hv
  apply propext
  constructor
  · intro h
    rcases (iff_of_eq hv).mp ⟨mono_piece g k hr h.1,h.2⟩ with hi|hi
    · exact .inl ⟨h.1.2.1,⟨hi.2.1.1,h.1.2.2.1.2⟩,hi.2.2⟩
    exact .inr ⟨⟨hi.1.1,h.1.2.2.1.2⟩,hi.2.1,h.1.2.2.2.2⟩
  rintro (h|h)
  · have hh := (iff_of_eq hv).mpr (.inl
      ⟨⟨h.1.1,h.1.2.trans_le hr⟩,⟨h.2.1.1,h.2.1.2.trans_le hr⟩,h.2.2⟩)
    exact ⟨⟨hh.1.1,h.1,⟨he.trans_lt h.2.1.1,h.2.1.2⟩,h.2.2.1,h.2.2.2.trans_le hd'⟩,hh.2⟩
  have hh := (iff_of_eq hv).mpr (.inr
    ⟨⟨h.1.1,h.1.2.trans_le hr⟩,h.2.1,h.2.2.trans_le hr⟩)
  exact ⟨⟨hh.1.1,⟨h.1.1.1.1,h.1.1.1.2.trans_le (hd.trans hd')⟩,
    ⟨a.term.sel.orient.trans_lt h.1.1.high,h.1.2⟩,he.trans_lt h.2.1,h.2.2⟩,hh.2⟩

include b
theorem partial_gain (ha : area f=0) (hd : lowerCut g≤d) (hd' : d≤edge g) (hr : edge g≤r)
    (hk : Measurable k)
    (he : ∀ᵐ v : T, lowerCut (flipOuter g)<v.1 → gate g v.2.1 v.2.2 → k v = true)
    (hs : piece g k r \ piece g k d =ᵐ[volume] midSet g d r ∪ endSet g d r) :
    score g k r = score g k (edge g) + (prim f g r-prim f g (edge g)) +
      gain (u g) (q g-t g) ((r:ℝ)-d) - gain (u g) (q g-t g) ((edge g:ℝ)-d) := by
  have ht := a.term.sel.orient.trans hd
  have h₁ := slab_score_cross a b hk ht (hd'.trans hr) hr he hs
  have h₂ := slab_score_cross a b hk ht hd' le_rfl he (cut_single a hd hd' hr hs)
  rw [ha] at h₁ h₂
  unfold gain
  linarith only [h₁,h₂]

#print axioms partial_gain

end Colouring.Continuum.CrossStrip
