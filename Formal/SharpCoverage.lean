module

public import SharpChecker

@[expose] public section


/-! A closed cover certificate is a tree of dyadic bisections. The
midpoint belongs to both children. No grid restriction on the
underlying real variables enters this definition. -/

namespace Colouring.Sharp.Cover
open Colouring.Dyadic

def Covered (W Δ δ : Box) : Prop := ∃ c : Cut, verify W Δ δ c = true

variable {W Δ δ : Box}

theorem certify (c : Cut) (h : verify W Δ δ c = true) : Covered W Δ δ := ⟨c,h⟩

theorem joinX (hl : Covered (BoxLo W) Δ δ) (hr : Covered (BoxHi W) Δ δ) : Covered W Δ δ := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.x l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

theorem joinY (hl : Covered W (BoxLo Δ) δ) (hr : Covered W (BoxHi Δ) δ) : Covered W Δ δ := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.y l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

theorem joinZ (hl : Covered W Δ (BoxLo δ)) (hr : Covered W Δ (BoxHi δ)) : Covered W Δ δ := by
  obtain ⟨l,hl⟩ := hl
  obtain ⟨r,hr⟩ := hr
  exact ⟨.z l r,Bool.and_eq_true_iff.mpr ⟨hl,hr⟩⟩

theorem split_holds {x : ℝ} (h : W.Holds x) : (BoxLo W).Holds x ∨ (BoxHi W).Holds x := by
  rcases le_total x (Box.value ((W.lo+W.hi)/2)) with hl|hr
  · exact Or.inl (fun hv => ⟨(h hv).1,hl⟩)
  · exact Or.inr (fun hv => ⟨hr,(h hv).2⟩)

end Colouring.Sharp.Cover
