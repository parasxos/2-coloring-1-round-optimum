module

public import Colouring.Sampling

@[expose] public section


open MeasureTheory ProbabilityTheory
open scoped unitInterval

namespace Colouring

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- Every window of three distinct iid indices has exactly the triple product law,
    even though the two adjacent windows are dependent. -/
private theorem window_law (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    HasLaw (fun x : Fin 4 → X => (x i,x j,x k)) (μ.prod (μ.prod μ))
      (Measure.pi (fun _ : Fin 4 => μ)) := by
  let ν := Measure.pi (fun _ : Fin 4 => μ)
  let e (l : Fin 4) (x : Fin 4 → X) := x l
  have he : iIndepFun e ν :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hsingle (l) : HasLaw (e l) μ ν :=
    (measurePreserving_eval (fun _ : Fin 4 => μ) l).hasLaw
  have hpair := (he.indepFun hjk).hasLaw_prod (hsingle j) (hsingle k)
  exact (he.indepFun_prodMk (fun l => measurable_pi_apply l) j k i
    hij.symm hik.symm).symm.hasLaw_prod (hsingle i) hpair

/-- Changing a rule on a triple-product null set preserves the edge score. -/
theorem edgeValue_congr_ae {f g : X × X × X → Bool} (h : f =ᵐ[μ.prod (μ.prod μ)] g) :
    edgeValue f =ᵐ[Measure.pi (fun _ : Fin 4 => μ)] edgeValue g := by
  have pull (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :=
    ((window_law μ i j k hij hik hjk).measurePreserving
      (by fun_prop)).quasiMeasurePreserving.tendsto_ae.eventually h
  filter_upwards [pull 0 1 2 (by decide) (by decide) (by decide),
    pull 1 2 3 (by decide) (by decide) (by decide)] with x hl hr
  change f (x 0,x 1,x 2) = g (x 0,x 1,x 2) at hl
  change f (x 1,x 2,x 3) = g (x 1,x 2,x 3) at hr
  simp only [edgeValue, hl, hr]

/-- The expected score of a completed-measurable rule equals the probability of equality. -/
theorem agreement_eq_probability_ae {f : X × X × X → Bool}
    (hf : AEMeasurable f (μ.prod (μ.prod μ))) :
    agreement μ f = (Measure.pi (fun _ : Fin 4 => μ)).real
      {x | f (x 0,x 1,x 2) = f (x 1,x 2,x 3)} := by
  let g := hf.mk f
  have hedge : edgeValue f =ᵐ[Measure.pi (fun _ : Fin 4 => μ)] edgeValue g :=
    edgeValue_congr_ae μ hf.ae_eq_mk
  calc
    agreement μ f = agreement μ g := integral_congr_ae hedge
    _ = _ := agreement_eq_probability μ hf.measurable_mk
    _ = _ := by
      apply measureReal_congr
      filter_upwards [hedge] with x hx
      unfold edgeValue at hx
      split_ifs at hx <;> simp_all

/-- The probability statement for a rule with a measurable version. -/
theorem finite_to_iid_ae (K : ℝ)
    (hfinite : ∀ (n : ℕ), 1 ≤ n → ∀ F : Rule n, (13/54:ℝ) * n^4 - K*n^3 ≤ cost F)
    {f : X × X × X → Bool} (hf : AEMeasurable f (μ.prod (μ.prod μ))) :
    (13/54:ℝ) ≤ agreement μ f := by
  have eq := integral_congr_ae (edgeValue_congr_ae μ hf.ae_eq_mk)
  calc
    (13/54:ℝ) ≤ agreement μ (hf.mk f) := finite_to_iid K hfinite μ hf.measurable_mk
    _ = _ := eq.symm

/-- Infimum over all deterministic Boolean rules measurable for the completion
    of the fully independent triple law, including changes on arbitrary null subsets. -/
noncomputable def completedIidOptimum (μ : Measure X) : ℝ :=
  sInf {p : ℝ | ∃ f : X × X × X → Bool, NullMeasurable f (μ.prod (μ.prod μ)) ∧ p = agreement μ f}

theorem finite_to_completed_iidOptimum (K : ℝ)
    (hfinite : ∀ (n : ℕ), 1 ≤ n → ∀ F : Rule n, (13/54:ℝ) * n^4 - K*n^3 ≤ cost F) :
    (13/54:ℝ) ≤ completedIidOptimum μ := by
  apply le_csInf
  · exact ⟨_, fun _ => false, measurable_const.nullMeasurable, rfl⟩
  · rintro p ⟨f, hf, rfl⟩
    exact finite_to_iid_ae μ K hfinite hf.aemeasurable

end

theorem unitInterval_rule_of_finite (K : ℝ)
    (hfinite : ∀ (n : ℕ), 1 ≤ n → ∀ F : Rule n, (13/54:ℝ) * n^4 - K*n^3 ≤ cost F)
    {f : I × I × I → Bool}
    (hf : NullMeasurable f ((volume : Measure I).prod ((volume : Measure I).prod volume))) :
    (13/54:ℝ) ≤ agreement (volume : Measure I) f :=
  finite_to_iid_ae volume K hfinite hf.aemeasurable

theorem unitInterval_optimum_of_finite (K : ℝ)
    (hfinite : ∀ (n : ℕ), 1 ≤ n → ∀ F : Rule n, (13/54:ℝ) * n^4 - K*n^3 ≤ cost F) :
    (13/54:ℝ) ≤ completedIidOptimum (volume : Measure I) :=
  finite_to_completed_iidOptimum volume K hfinite

end Colouring
