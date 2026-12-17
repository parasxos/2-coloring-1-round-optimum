module

public import TreeMass

@[expose] public section


open MeasureTheory Set
open scoped unitInterval

noncomputable section
namespace Colouring.Tree

/-- At the jump, the middle seed lies in the removed block and at least one
outer seed survives. The output is zero when all seeds are removed. -/
def mixed (a b : I) := (seg b ×ˢ Ioc a b ×ˢ seg b) \ (Ioc a b ×ˢ Ioc a b ×ˢ Ioc a b)
def jump (a b : I) (f : Event) := f ∪ mixed a b

variable {a b : I} {f : Event}

lemma mixed_meas (a b : I) : MeasurableSet (mixed a b) :=
  ((seg_meas b).prod (measurableSet_Ioc.prod (seg_meas b))).diff
    (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc))

lemma jump_meas (a b : I) (hf : MeasurableSet f) : MeasurableSet (jump a b f) :=
  hf.union (mixed_meas a b)

lemma cube_mono (hab : a ≤ b) : cube a ⊆ cube b := by
  rintro ⟨x,y,z⟩ ⟨⟨hx,ex⟩,⟨hy,ey⟩,hz,ez⟩
  exact ⟨⟨hx,ex.trans hab⟩,⟨hy,ey.trans hab⟩,hz,ez.trans hab⟩

lemma jump_sub (hab : a ≤ b) (hs : f ⊆ cube a) : jump a b f ⊆ cube b := by
  rintro ⟨x,y,z⟩ (hf|⟨⟨hx,⟨hy,ey⟩,hz⟩,_⟩)
  · exact cube_mono hab (hs hf)
  · exact ⟨hx,⟨lt_of_le_of_lt (show (0:I) ≤ a from a.2.1) hy,ey⟩,hz⟩

lemma jump_M (hab : a ≤ b) (hs : f ⊆ cube a) :
    M (jump a b f) = M f + ((b:ℝ) - a) * (b:ℝ)^2 - ((b:ℝ) - a)^3 := by
  have hd : Disjoint f (mixed a b) :=
    disjoint_left.2 fun _ hf hm => not_lt.mpr (hs hf).2.1.2 hm.1.2.1.1
  have sub : Ioc a b ⊆ seg b := Ioc_subset_Ioc_left (show (0:I) ≤ a from a.2.1)
  have he : Ioc a b ×ˢ Ioc a b ×ˢ Ioc a b ⊆ seg b ×ˢ Ioc a b ×ˢ seg b :=
    fun _ h => ⟨sub h.1, h.2.1, sub h.2.2⟩
  rw [M, jump, measureReal_union hd (mixed_meas a b), mixed, measureReal_sdiff he
    (measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)), M]
  simp only [vprod, seg_len, len hab]
  ring

lemma jump_J (hab : a ≤ b) (hs : f ⊆ cube a) :
    J (jump a b f) = J f + (a:ℝ)^2 * ((b:ℝ) - a)^2 := by
  let B := seg a ×ˢ Ioc a b ×ˢ Ioc a b ×ˢ seg a
  have hm : MeasurableSet B := (seg_meas a).prod
    (measurableSet_Ioc.prod (measurableSet_Ioc.prod (seg_meas a)))
  have hd : Disjoint (both f) B :=
    disjoint_left.2 fun _ hf h => not_lt.mpr (hs hf.1).2.1.2 h.2.1.1
  have eq : both (jump a b f) = both f ∪ B := by
    ext ⟨x,y,z,w⟩
    have le0 : (0:I) ≤ a := a.2.1
    have h1 : (x,y,z) ∈ f → (x,y,z) ∈ cube a := fun h => hs h
    have h2 : (y,z,w) ∈ f → (y,z,w) ∈ cube a := fun h => hs h
    simp only [both, jump, mixed, B, mem_union, mem_sdiff, mem_preimage, left,
      mem_inter_iff, cube, mem_prod, seg, mem_Ioc] at h1 h2 ⊢
    grind
  rw [J, eq, measureReal_union hd hm, J]
  simp only [B, vprod, seg_len, len hab]
  ring

end Colouring.Tree
