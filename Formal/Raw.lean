module

public import Envelope
public import TreeDensity

@[expose] public section


/-! S03 for an arbitrary finite seed measure. Normalization changes
the price. The raw mean has degree three, with no fourth dummy rank. -/

open MeasureTheory Set Filter
open scoped unitInterval ENNReal Topology
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

theorem iid_support {g : Event} (hg : MeasurableSet g)
    (μ : Measure I) [IsProbabilityMeasure μ] {τ : ℝ} (ht : 0 < τ) :
    τ*((law₃ μ).real g-1/3) - (law₄ μ).real (both g) ≤ 8*gamma*τ^4 := by
  obtain ⟨f,hf⟩ := iid_decoder μ
  have h₃ := hf.prod (hf.prod hf)
  have h₄ := hf.prod h₃
  let G := Prod.map f (Prod.map f f) ⁻¹' g
  have he : both G = Prod.map f (Prod.map f (Prod.map f f)) ⁻¹' both g := by
    ext x; rfl
  have hm : M G = (law₃ μ).real g := h₃.measureReal_preimage hg.nullMeasurableSet
  have hj : J G = (law₄ μ).real (both g) := by
    rw [J,he]
    exact h₄.measureReal_preimage (both_meas hg).nullMeasurableSet
  rw [← hm,← hj]
  exact universal_support (hg.preimage h₃.measurable) τ ht

theorem raw_support {g : Event} (hg : MeasurableSet g)
    (μ : Measure I) [IsFiniteMeasure μ] {τ : ℝ} (ht : 0 < τ)
    (hL : 0 < μ.real univ) :
    τ*(law₃ μ).real g - (law₄ μ).real (both g) ≤ τ*(μ.real univ)^3/3+8*gamma*τ^4 := by
  have hz : μ univ ≠ 0 := fun h => by simp [measureReal_def,h] at hL
  let a := (μ univ)⁻¹
  have : IsProbabilityMeasure (a • μ) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hz (measure_ne_top μ _)⟩
  have hi := iid_support hg (a • μ) (div_pos ht hL)
  have ha : a.toReal = (μ.real univ)⁻¹ := ENNReal.toReal_inv _
  have sm {α : Type} [MeasurableSpace α] (ν : Measure α) (s : Set α) :
      (a • ν).real s = a.toReal*ν.real s := by
    simp [measureReal_def,ENNReal.toReal_mul]
  simp only [law₄,law₃,Measure.prod_smul_left,Measure.prod_smul_right,
    sm,ha] at hi
  unfold law₄ law₃
  field_simp at hi
  linarith only [hi]

end Colouring.Continuum
#print axioms Colouring.Continuum.raw_support
