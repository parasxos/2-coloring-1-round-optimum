module

public import SharpHighEvent

@[expose] public section


/-! Four consecutive ranks with an inserted type. Only two
placements of a single H, two placements of two H's and one
placement of three H's can collide. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.High
open Colouring.Tree

variable {g : Event} {A B : Set (I × I)} {q : I} {β : ℝ} {μ : Measure I} [IsFiniteMeasure μ]

private lemma full_diff {S : Set Triple} (hh : MeasurableSet S) (h : S ≤ᵐ[law₃ μ] g) :
    (law₃ μ).real (g \ S) = (law₃ μ).real g - (law₃ μ).real S := by
  rw [measureReal_sdiff' hh]
  have he : g ∪ S =ᵐ[law₃ μ] g := by
    filter_upwards [h] with p hp
    exact or_iff_left_of_imp hp
  rw [measureReal_congr he]

private lemma left_mass (μ : Measure I) [IsFiniteMeasure μ] (hb : MeasurableSet B) :
    (law₃ μ).real {p | (p.1,p.2.1) ∈ B} = (μ.prod μ).real B * μ.real univ := by
  have he := (measurePreserving_prodAssoc μ μ μ).measureReal_preimage
    (hb.preimage (measurable_fst.prodMk measurable_snd.fst)).nullMeasurableSet
  have h : (MeasurableEquiv.prodAssoc : (I × I) × I ≃ᵐ Triple) ⁻¹'
      {p : Triple | (p.1,p.2.1) ∈ B} = B ×ˢ univ := by
    ext x
    exact (and_iff_left (mem_univ x.2)).symm
  change (law₃ μ).real {p | (p.1,p.2.1) ∈ B} = _
  rw [← measureReal_prod_prod,← h]
  exact he.symm

set_option maxHeartbeats 1400000 in
theorem collision_count (hg : MeasurableSet g) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hd : Disjoint A B) (hq : ∀ p ∈ A, q < p.2)
    (h : ∀ᵐ x ∂μ, x ≠ 0) (hβ : 0 ≤ β)
    (hA : ∀ᵐ p ∂law₃ μ, p.2 ∈ A → p ∈ g)
    (hB : ∀ᵐ p ∂law₃ μ, (p.1,p.2.1) ∈ B → p ∈ g) :
    let l := μ.real univ
    let U := (μ.prod μ).real A
    let W := (μ.prod μ).real B
    let s := μ.real (Ioi q)
    let m := (law₃ μ).real g
    (law₄ (extend μ β)).real (both (insertHigh g A B q)) =
      (law₄ μ).real (both g) + β*(2*m-l*(U+W)) +
        β^2*(l^2+l*s-2*U-W) + β^3*s := by
  let G := both (insertHigh g A B q)
  have hq' : ¬ q < 0 := not_lt.mpr q.2.1
  have hz : (0,0,0,0) ∉ G := by simp [G,both,left,insertHigh,hq']
  have h₀ : (law₄ μ).real G = (law₄ μ).real (both g) := by
    apply measureReal_congr
    filter_upwards [nz₄ h] with p ⟨x,y,z,w⟩
    simp [G,both,left,insertHigh,x,y,z,w]
  have e1 : (law₃ μ).real {p | (0,p.1,p.2.1,p.2.2) ∈ G} = (law₃ μ).real (g \ {p | (p.1,p.2.1) ∈ B}) := by
    apply measureReal_congr
    filter_upwards [nz₃ h] with p ⟨x,y,z⟩
    simp [G,both,left,insertHigh,x,y,z] <;> tauto
  have e2 : (law₃ μ).real {p | (p.1,0,p.2.1,p.2.2) ∈ G} = (law₃ μ).real ∅ := by
    apply measureReal_congr
    filter_upwards [nz₃ h] with p ⟨x,y,z⟩
    simp [G,both,left,insertHigh,x,y,z]
  have e3 : (law₃ μ).real {p | (p.1,p.2.1,0,p.2.2) ∈ G} = (law₃ μ).real ∅ := by
    apply measureReal_congr
    filter_upwards [nz₃ h] with p ⟨x,y,z⟩
    simp [G,both,left,insertHigh,x,y,z]
  have e4 : (law₃ μ).real {p | (p.1,p.2.1,p.2.2,0) ∈ G} = (law₃ μ).real (g \ (univ ×ˢ A)) := by
    apply measureReal_congr
    filter_upwards [nz₃ h] with p ⟨x,y,z⟩
    simp [G,both,left,insertHigh,x,y,z]
  have e5 : (μ.prod μ).real {p | (0,0,p.1,p.2) ∈ G} = (μ.prod μ).real ∅ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,both,left,insertHigh,x,y]
  have e6 : (μ.prod μ).real {p | (0,p.1,0,p.2) ∈ G} = (μ.prod μ).real ∅ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,both,left,insertHigh,x,y]
  have e7 : (μ.prod μ).real {p | (0,p.1,p.2,0) ∈ G} = (μ.prod μ).real (A ∪ B)ᶜ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,both,left,insertHigh,x,y] <;> tauto
  have e8 : (μ.prod μ).real {p | (p.1,0,0,p.2) ∈ G} = (μ.prod μ).real ∅ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,both,left,insertHigh,x,y]
  have e9 : (μ.prod μ).real {p | (p.1,0,p.2,0) ∈ G} = (μ.prod μ).real ∅ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,both,left,insertHigh,x,y]
  have e10 : (μ.prod μ).real {p | (p.1,p.2,0,0) ∈ G} = (μ.prod μ).real ((univ ×ˢ Ioi q) \ A) := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,both,left,insertHigh,x,y] <;> tauto
  have e11 : μ.real {p | (0,0,0,p) ∈ G} = μ.real ∅ := by
    apply measureReal_congr
    filter_upwards [h] with p x
    simp [G,both,left,insertHigh,x]
  have e12 : μ.real {p | (0,0,p,0) ∈ G} = μ.real ∅ := by
    apply measureReal_congr
    filter_upwards [h] with p x
    simp [G,both,left,insertHigh,x]
  have e13 : μ.real {p | (0,p,0,0) ∈ G} = μ.real (Ioi q) := by
    apply measureReal_congr
    filter_upwards [h] with p x
    simp [G,both,left,insertHigh,x]
  have e14 : μ.real {p | (p,0,0,0) ∈ G} = μ.real ∅ := by
    apply measureReal_congr
    filter_upwards [h] with p x
    simp [G,both,left,insertHigh,hq',x]
  have hm : (μ.prod μ).real univ = μ.real univ*μ.real univ := by
    rw [← univ_prod_univ,measureReal_prod_prod]
  have h₁ := full_diff (hb.preimage (measurable_fst.prodMk measurable_snd.fst)) hB
  have h₂ := full_diff (MeasurableSet.univ.prod ha)
    (hA.mono fun _ h h' => h h'.2)
  have h₃ : A ⊆ univ ×ˢ Ioi q := fun p hp => ⟨mem_univ _,hq p hp⟩
  have h₄ : (law₃ μ).real (univ ×ˢ A) = μ.real univ*(μ.prod μ).real A := measureReal_prod_prod _ _
  change (law₃ μ).real (g \ {p | (p.1,p.2.1) ∈ B}) =
    (law₃ μ).real g - (law₃ μ).real {p | (p.1,p.2.1) ∈ B} at h₁
  dsimp only
  rw [quad μ hβ (both_meas (insert_meas hg ha hb q)) hz,h₀,
    e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,
    h₁,h₂,left_mass μ hb,h₄,measureReal_compl (ha.union hb),hm,measureReal_union hd hb,
    measureReal_sdiff h₃ ha,measureReal_prod_prod]
  simp only [measureReal_empty]
  ring

#print axioms collision_count
end Colouring.Continuum.High
