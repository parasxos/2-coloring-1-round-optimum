module

public import SharpHighLaw

@[expose] public section


/-! The new high label is represented by 0. Its center is inactive
on old exterior labels. A full opposite degree permits deleting a
single exterior entry. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.High
open Colouring.Tree

def insertHigh (g : Event) (A B : Set (I × I)) (q : I) : Event :=
  {p | (p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p ∈ g) ∨
    (p.1 = 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 ∧ p.2 ∉ B) ∨
    (p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 = 0 ∧ (p.1,p.2.1) ∉ A) ∨
    (p.1 = 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 = 0) ∨
    (q < p.1 ∧ p.2.1 = 0 ∧ p.2.2 = 0)}

variable {g : Event} {A B : Set (I × I)} {q : I} {β : ℝ} {μ : Measure I} [IsFiniteMeasure μ]

lemma insert_meas (hg : MeasurableSet g) (ha : MeasurableSet A) (hb : MeasurableSet B) (q : I) :
    MeasurableSet (insertHigh g A B q) := by
  have x : MeasurableSet {p : Triple | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have y : MeasurableSet {p : Triple | p.2.1 = 0} :=
    measurableSet_eq_fun measurable_snd.fst measurable_const
  have z : MeasurableSet {p : Triple | p.2.2 = 0} :=
    measurableSet_eq_fun measurable_snd.snd measurable_const
  exact (x.compl.inter (y.compl.inter (z.compl.inter hg))).union
    ((x.inter (y.compl.inter (z.compl.inter (hb.compl.preimage measurable_snd)))).union
      ((x.compl.inter (y.compl.inter (z.inter
        (ha.compl.preimage (measurable_fst.prodMk measurable_snd.fst))))).union
        ((x.inter (y.compl.inter z)).union
          ((measurableSet_lt measurable_const measurable_fst).inter (y.inter z)))))

lemma nz₂ (h : ∀ᵐ x ∂μ, x ≠ 0) : ∀ᵐ p ∂μ.prod μ, p.1 ≠ 0 ∧ p.2 ≠ 0 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae h)

lemma nz₃ (h : ∀ᵐ x ∂μ, x ≠ 0) :
    ∀ᵐ p ∂law₃ μ, p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2 ≠ 0 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae (nz₂ h))

lemma nz₄ (h : ∀ᵐ x ∂μ, x ≠ 0) :
    ∀ᵐ p ∂law₄ μ, p.1 ≠ 0 ∧ p.2.1 ≠ 0 ∧ p.2.2.1 ≠ 0 ∧ p.2.2.2 ≠ 0 :=
  (Measure.quasiMeasurePreserving_fst.ae h).and (Measure.quasiMeasurePreserving_snd.ae (nz₃ h))

theorem mean_count (hg : MeasurableSet g) (ha : MeasurableSet A) (hb : MeasurableSet B)
    (q : I) (h : ∀ᵐ x ∂μ, x ≠ 0) (hβ : 0 ≤ β) :
    let l := μ.real univ
    let U := (μ.prod μ).real A
    let W := (μ.prod μ).real B
    let s := μ.real (Ioi q)
    (law₃ (extend μ β)).real (insertHigh g A B q) =
      (law₃ μ).real g + β*(2*l^2-U-W) + β^2*(l+s) := by
  let G := insertHigh g A B q
  have hq : ¬ q < 0 := not_lt.mpr q.2.1
  have hz : (0,0,0) ∉ G := by simp [G,insertHigh,hq]
  have h₀ : (law₃ μ).real G = (law₃ μ).real g := by
    apply measureReal_congr
    filter_upwards [nz₃ h] with p ⟨x,y,z⟩
    simp [G,insertHigh,x,y,z]
  have h₁ : (μ.prod μ).real {p | (0,p.1,p.2) ∈ G} = (μ.prod μ).real Bᶜ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,insertHigh,x,y]
  have h₂ : (μ.prod μ).real {p | (p.1,0,p.2) ∈ G} = (μ.prod μ).real ∅ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,insertHigh,x,y]
  have h₃ : (μ.prod μ).real {p | (p.1,p.2,0) ∈ G} = (μ.prod μ).real Aᶜ := by
    apply measureReal_congr
    filter_upwards [nz₂ h] with p ⟨x,y⟩
    simp [G,insertHigh,x,y]
  have h₄ : μ.real {x | (0,0,x) ∈ G} = μ.real ∅ := by
    apply measureReal_congr
    filter_upwards [h] with p x
    simp [G,insertHigh,x]
  have h₅ : μ.real {x | (0,x,0) ∈ G} = μ.real univ := by
    apply measureReal_congr
    filter_upwards [h] with p x
    simp [G,insertHigh,x]
  have h₆ : μ.real {x | (x,0,0) ∈ G} = μ.real (Ioi q) := by
    apply measureReal_congr
    filter_upwards [h] with p x
    simp [G,insertHigh,x]
  have hm : (μ.prod μ).real univ = μ.real univ*μ.real univ := by
    rw [← univ_prod_univ,measureReal_prod_prod]
  dsimp only
  rw [triple μ hβ (insert_meas hg ha hb q) hz,h₀,h₁,h₂,h₃,h₄,h₅,h₆,
    measureReal_empty,measureReal_empty,measureReal_compl ha,measureReal_compl hb,hm]
  ring

#print axioms mean_count
end Colouring.Continuum.High
