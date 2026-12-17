module

public import StrictPairedCount

@[expose] public section


/-! A15. Adjacent products touching low ranks start with a high-low action. -/
open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.OneFlat
open ZPlateau Hessian Strip Large Colouring.Tree
open Collapse (Bounded)
variable {f g h : Rule} {e X s m l i j r w x y : I} {p : Blocks}
variable (a : Endpoint f g e X s m) (b : FlatLow f (lowerCut (flipOuter f))) (c : Prefix f g h l p)


variable (hl : (l:ℝ)<t g)
include a hl
lemma last_in_P {v : T} (h : v∈A₀ g l) : v.2.2∈P g l := by
  rcases h.2 with he|he
  · exact strip_high a hl he.2
  exact strip_high a hl ⟨he.1.high,he.2⟩

lemma high_not_low {v:T} (h : v∈hits g l)
    (hu : v.1∈P g l) (hv : v.2.1∈P g l) : v∈R₀ g l := by
  rcases h with (h|h)|h
  · exact (low_high h.1 hu).elim
  · exact (low_high h.2.1 hv).elim
  exact h

theorem hits_count : both (hits g l) = (P g l ×ˢ A₀ g l) ∪ both (R₀ g l) := by
  ext v
  constructor
  · rintro ⟨hu,hv⟩
    rcases hu with (h₁|h₁)|h₁
    · have h₂ : v.2.2.1∈P g l := last_in_P a hl h₁
      rcases hv with (hv|hv)|hv
      · rcases hv.2 with h|h
        · exact (low_high h.1 h₂).elim
        rcases h₁.2 with he|he
        · exact (h.1.1.2.not_gt he.2.1).elim
        exact (low_high hv.1 (band_high a hl he.1.1)).elim
      · exact (low_high hv.2.1 h₂).elim
      rcases h₁.2 with he|he
      · exact (low_high he.1 hv.2.1).elim
      have hh := threshold_of_bit a.flat.alt (show g (v.2.1,v.2.2.1,v.2.2.2)=true from hv.1)
      exact (he.1.2.not_ge (hh.trans (threshold_le_upperTrace _ _
        (hv.2.2.2.2.trans_le (σ l).2.2)))).elim
    · refine .inl ⟨h₁.1,?_⟩
      rcases hv with (hv|hv)|hv
      · exact hv
      · exact (low_high h₁.2.1 hv.1).elim
      exact (low_high h₁.2.1 hv.2.1).elim
    exact .inr ⟨h₁,high_not_low a hl hv h₁.2.2.1 h₁.2.2.2⟩
  rintro (h₁|h₁)
  · refine ⟨.inl (.inr ⟨h₁.1,h₁.2.1,?_⟩),.inl (.inl h₁.2)⟩
    rcases h₁.2.2 with h|h
    · exact .inl h.1
    exact .inr (band_high a hl h.1.1)
  exact ⟨.inr h₁.1,.inr h₁.2⟩

#print axioms hits_count

end Colouring.Continuum.OneFlat
