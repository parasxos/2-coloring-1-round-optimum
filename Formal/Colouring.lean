module

public import Colouring.Finite
public import Colouring.Unrestricted

@[expose] public section


open MeasureTheory
open scoped unitInterval

namespace Colouring

/-- A common binary rule on three consecutive iid labels cannot have
    adjacent agreement probability smaller than 13/54. -/
theorem iid_lower_bound {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (f : X × X × X → Bool)
    (hf : NullMeasurable f (μ.prod (μ.prod μ))) :
    (13/54 : ℝ) ≤ (Measure.pi (fun _ : Fin 4 => μ)).real
      {x | f (x 0,x 1,x 2) = f (x 1,x 2,x 3)} := by
  rw [← agreement_eq_probability_ae μ hf.aemeasurable]
  exact finite_to_iid_ae μ 7 finite_bound hf.aemeasurable

/-- The uniform unit interval formulation. The two windows share two seeds. -/
theorem universal_lower_bound (f : I × I × I → Bool)
    (hf : NullMeasurable f ((volume : Measure I).prod ((volume : Measure I).prod volume))) :
    (13/54 : ℝ) ≤ (Measure.pi (fun _ : Fin 4 => (volume : Measure I))).real
      {x | f (x 0,x 1,x 2) = f (x 1,x 2,x 3)} :=
  iid_lower_bound volume f hf

/-- The infimum over all rules measurable for the completed uniform triple law. -/
theorem optimum_lower_bound :
    (13/54 : ℝ) ≤ completedIidOptimum (volume : Measure I) :=
  unitInterval_optimum_of_finite 7 finite_bound

/-- The equivalent bound when using the product Borel sigma algebra. -/
theorem borel_optimum_lower_bound :
    (13/54 : ℝ) ≤ iidOptimum (volume : Measure I) :=
  finite_to_iidOptimum 7 finite_bound volume

end Colouring

#print axioms Colouring.finite_bound
#print axioms Colouring.iid_lower_bound
#print axioms Colouring.universal_lower_bound
#print axioms Colouring.optimum_lower_bound
#print axioms Colouring.borel_optimum_lower_bound
