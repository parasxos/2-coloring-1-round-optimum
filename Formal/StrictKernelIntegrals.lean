module

public import StrictKernelData

@[expose] public section


/-! Bounded measurable fields in the zero-tilt Hessian. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open Collapse
variable {f : Rule}

lemma D_bd (hf : Measurable f) : Bounded (fun p : I × I => D f p.1 p.2) := byOut hf
lemma N_bd (hf : Measurable f) : Bounded (fun p : I × I => N f p.1 p.2) := bn hf

lemma charge_bd (hf : Measurable f) : Bounded (fun p : I × I => charge f p.1 p.2) :=
  Bounded.row (g:=fun p : (I × I) × I => W f p.1.1 p.1.2 p.2 * D f p.1.2 p.2)
    (((bbits hf).comp (by fun_prop)).mul ((byOut hf).comp (by fun_prop)))

lemma K_bd (hf : Measurable f) : Bounded (fun p : I × I => K f p.1 p.2) :=
  ((((D_bd hf).add (N_bd hf)).sub ((D_bd hf).mul (N_bd hf))).sub (charge_bd hf)).sub
    ((charge_bd (flipOuter_meas hf)).comp measurable_swap)

lemma Z_bd (hf : Measurable f) : Bounded (fun p : I × I => Z f p.1 p.2) :=
  Bounded.row (g:=fun p : (I × I) × I => W f p.1.1 p.2 p.1.2 *
    (1 - N f p.1.1 p.2 - D f p.2 p.1.2))
    (((bbits hf).comp (by fun_prop)).mul
      (((Bounded.const 1).sub ((bn hf).comp (by fun_prop))).sub ((byOut hf).comp (by fun_prop))))

lemma row₂ {X : Type} [MeasurableSpace X] {g : X × (I × I) → ℝ} (hg : Bounded g) :
    Bounded (fun x => ∫ y, g (x,y)) := by
  obtain ⟨c,hc⟩ := hg.bound
  refine ⟨hg.meas.stronglyMeasurable.integral_prod_right'.measurable,c,?_⟩
  intro x
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (integrable_const c)
    (Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hc (x,y)))).trans (by simp))

lemma outer_bd (hf : Measurable f) : Bounded (fun p : I × I => outer f p.1 p.2) :=
  row₂ (g:=fun p : (I × I) × (I × I) => W f p.1.1 p.2.1 p.2.2 * W f p.2.1 p.2.2 p.1.2)
    (((bbits hf).comp (by fun_prop)).mul ((bbits hf).comp (by fun_prop)))

lemma F₂_bd (hf : Measurable f) : Bounded (fun p : I × I => F₂ f p.1 p.2) :=
  ((K_bd hf).add (Z_bd hf)).sub (outer_bd hf)

lemma m₁_bd (hf : Measurable f) : Bounded (m₁ f) :=
  (((D_bd hf).row).add ((N_bd hf).comp measurable_swap).row).add
    ((D_bd hf).comp measurable_swap).row

lemma m₁_int (hf : Measurable f) : Integrable (m₁ f) volume := (m₁_bd hf).int

lemma kernel_bd (hf : Measurable f) : Bounded (fun p : I × I => kernel f p.1 p.2) :=
  ((((F₂_bd hf).add ((F₂_bd hf).comp measurable_swap)).add ((m₁_bd hf).comp measurable_fst)).add
    ((m₁_bd hf).comp measurable_snd)).sub (Bounded.const _)

lemma kernel_int (hf : Measurable f) :
    Integrable (fun p : I × I => kernel f p.1 p.2) volume := (kernel_bd hf).int

#print axioms kernel_int
end Colouring.Continuum.Hessian
