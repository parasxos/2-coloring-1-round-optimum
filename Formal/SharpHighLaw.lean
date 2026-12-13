import Raw

/-! A single new label H is implemented as an atom at zero.
These identities expand the product law by the occupied slots,
before using that zero is null under the old law. -/

open MeasureTheory Set
open scoped unitInterval ENNReal
noncomputable section
namespace Colouring.Continuum.High
open Colouring.Tree

def extend (μ : Measure I) (β : ℝ) := μ + β.toNNReal • Measure.dirac (0:I)

variable {μ : Measure I} [IsFiniteMeasure μ] {β : ℝ}

instance (μ : Measure I) [IsFiniteMeasure μ] (β : ℝ) : IsFiniteMeasure (extend μ β) := by
  unfold extend
  infer_instance

private lemma plus_real {X : Type} [MeasurableSpace X] (a b : Measure X)
    [IsFiniteMeasure a] [IsFiniteMeasure b] (S : Set X) :
    (a+b).real S = a.real S + b.real S := measureReal_add_apply

private lemma smul_real {X : Type} [MeasurableSpace X] (hβ : 0 ≤ β) (a : Measure X) (S : Set X) :
    (β.toNNReal • a).real S = β * a.real S := by
  rw [measureReal_nnreal_smul_apply,Real.coe_toNNReal _ hβ]

lemma mass (μ : Measure I) [IsFiniteMeasure μ] (hβ : 0 ≤ β) :
    (extend μ β).real univ = μ.real univ + β := by
  rw [extend,plus_real,smul_real hβ,show (Measure.dirac (0:I)).real univ = 1 from probReal_univ,mul_one]

private lemma prod_map_right {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure I) [IsFiniteMeasure μ] (ν : Measure X) [IsFiniteMeasure ν]
    {g : X → Y} (hg : Measurable g) :
    μ.prod (ν.map g) = (μ.prod ν).map (fun p => (p.1,g p.2)) := by
  have h := Measure.map_prod_map μ ν measurable_id hg
  rw [Measure.map_id] at h
  exact h

private lemma atom_real {X : Type} [MeasurableSpace X] (x : X) {S : Set X}
    (hs : MeasurableSet S) (hx : x ∉ S) : (Measure.dirac x).real S = 0 := by
  rw [measureReal_def,Measure.dirac_apply' _ hs,indicator_of_notMem hx,ENNReal.toReal_zero]

set_option maxHeartbeats 600000 in
theorem triple (μ : Measure I) [IsFiniteMeasure μ] (hβ : 0 ≤ β) {S : Set Triple}
    (hs : MeasurableSet S) (hz : ((0,0,0) : Triple) ∉ S) :
    (law₃ (extend μ β)).real S = (law₃ μ).real S +
      β * ((μ.prod μ).real {p | (0,p.1,p.2) ∈ S} +
        (μ.prod μ).real {p | (p.1,0,p.2) ∈ S} +
        (μ.prod μ).real {p | (p.1,p.2,0) ∈ S}) +
      β^2 * (μ.real {x | (0,0,x) ∈ S} + μ.real {x | (0,x,0) ∈ S} +
        μ.real {x | (x,0,0) ∈ S}) := by
  unfold law₃ extend
  simp only [↓ Measure.add_prod,↓ Measure.prod_add,↓ Measure.prod_smul_left,↓ Measure.prod_smul_right,
    plus_real,smul_real hβ]
  simp only [Measure.dirac_prod_dirac]
  simp (disch := first | assumption | measurability | fun_prop) only [
    Measure.dirac_prod,Measure.prod_dirac,prod_map_right,map_measureReal_apply]
  rw [atom_real _ hs hz]
  simp only [preimage]
  ring!

set_option maxHeartbeats 1600000 in
theorem quad (μ : Measure I) [IsFiniteMeasure μ] (hβ : 0 ≤ β) {S : Set Tree.Quad}
    (hs : MeasurableSet S) (hz : ((0,0,0,0) : Tree.Quad) ∉ S) :
    (law₄ (extend μ β)).real S = (law₄ μ).real S +
      β * ((law₃ μ).real {p | (0,p.1,p.2.1,p.2.2) ∈ S} +
        (law₃ μ).real {p | (p.1,0,p.2.1,p.2.2) ∈ S} +
        (law₃ μ).real {p | (p.1,p.2.1,0,p.2.2) ∈ S} +
        (law₃ μ).real {p | (p.1,p.2.1,p.2.2,0) ∈ S}) +
      β^2 * ((μ.prod μ).real {p | (0,0,p.1,p.2) ∈ S} +
        (μ.prod μ).real {p | (0,p.1,0,p.2) ∈ S} +
        (μ.prod μ).real {p | (0,p.1,p.2,0) ∈ S} +
        (μ.prod μ).real {p | (p.1,0,0,p.2) ∈ S} +
        (μ.prod μ).real {p | (p.1,0,p.2,0) ∈ S} +
        (μ.prod μ).real {p | (p.1,p.2,0,0) ∈ S}) +
      β^3 * (μ.real {x | (0,0,0,x) ∈ S} + μ.real {x | (0,0,x,0) ∈ S} +
        μ.real {x | (0,x,0,0) ∈ S} + μ.real {x | (x,0,0,0) ∈ S}) := by
  unfold law₄ law₃ extend
  simp only [↓ Measure.add_prod,↓ Measure.prod_add,↓ Measure.prod_smul_left,↓ Measure.prod_smul_right,
    plus_real,smul_real hβ]
  simp only [Measure.dirac_prod_dirac]
  simp (disch := first | assumption | measurability | fun_prop) only [
    Measure.dirac_prod,Measure.prod_dirac,prod_map_right,map_measureReal_apply]
  simp only [↓ Measure.prod_add,↓ Measure.prod_smul_right,plus_real,smul_real hβ]
  simp (disch := first | assumption | measurability | fun_prop) only [prod_map_right,map_measureReal_apply]
  rw [atom_real _ hs hz]
  simp only [preimage]
  ring!

#print axioms quad
end Colouring.Continuum.High
