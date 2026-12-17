module

public import StrictTieEndpoint

@[expose] public section


/-!
Z02. Simultaneous zero degrees are null, by the strict response alone.
No preliminary theorem about endpoint bands is needed.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def inDeg (f : Rule) (p : I × I) := mass (fun z => f (z,p))
def outDeg (f : Rule) (p : I × I) := mass (fun z => f (p.1,p.2,z))

theorem inDeg_meas {f : Rule} (hf : Measurable f) : Measurable (inDeg f) :=
  mass_meas (f := fun p : I × I => fun z => f (z,p)) (hf.comp measurable_swap)
theorem outDeg_meas {f : Rule} (hf : Measurable f) : Measurable (outDeg f) :=
  mass_meas (f := fun p : I × I => fun z => f (p.1,p.2,z)) (hf.comp (by fun_prop))

theorem mass_one_ae {u : I → Bool} (hu : Measurable u) (h : (mass u:ℝ) = 1) :
    ∀ᵐ l, u l = true := by
  have hs : MeasurableSet {l | u l = true} := measurableSet_eq_fun hu measurable_const
  have e : volume.real {l | u l = true}ᶜ = 0 := by
    rw [measureReal_compl hs,probReal_univ,show volume.real {l | u l = true} = 1 from h,sub_self]
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp e

theorem mass_zero_ae {u : I → Bool} (h : (mass u:ℝ) = 0) : ∀ᵐ l, u l = false := by
  have e : ∀ᵐ l, u l ≠ true := by
    rw [ae_iff]; simpa using (measureReal_eq_zero_iff (measure_ne_top volume {l | u l = true})).mp h
  filter_upwards [e] with l hl
  cases eq : u l <;> simp_all

variable {f : Rule}

theorem prior_response (h : Minimal 0 f) (hf : Measurable f) :
    ∀ᵐ p : I × I, ∀ᵐ l : I, f (l,p) = true ↔
      (inDeg f (l,p.1):ℝ) + outDeg f p < 1 := by
  have e := strict_response hf h
  norm_num at e
  have w : MeasurePreserving Prod.swap (volume : Measure ((I × I) × I)) volume :=
    Measure.measurePreserving_swap
  have a := w.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at a
  exact Measure.ae_ae_of_ae_prod a

private def Solid (f : Rule) (i : I) := ∀ᵐ z : I, (inDeg f (z,i):ℝ) = 1

private theorem no_solid (hf : Measurable f) (h : Minimal 0 f) : ∀ᵐ i, ¬ Solid f i := by
  have e : ∀ᵐ p : I × I, (inDeg f p:ℝ) = 1 → ¬ Solid f p.1 := by
    filter_upwards [prior_response h hf] with p hp
    intro hn hu
    have hu' := mass_one_ae (u:=fun z => f (z,p))
      (hf.comp (measurable_id.prodMk measurable_const)) hn
    obtain ⟨z,hz,hz',hz''⟩ := (hp.and (hu'.and hu)).exists
    linarith only [hz.mp hz',hz'',(outDeg f p).2.1]
  have w : MeasurePreserving Prod.swap (volume : Measure (I × I)) volume :=
    Measure.measurePreserving_swap
  have a := w.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at a
  by_contra hn
  obtain ⟨i,hi,hu⟩ := ((Measure.ae_ae_of_ae_prod a).and_frequently
    (not_eventually.mp hn)).exists
  have hs : Solid f i := not_not.mp hu
  exact hn ((hi.and hs).mono fun _ hz => hz.1 hz.2)

theorem no_double_zero (hf : Measurable f) (h : Minimal 0 f) :
    ∀ᵐ p : I × I, (inDeg f p:ℝ) = 0 → (outDeg f p:ℝ) ≠ 0 := by
  have a : ∀ᵐ p : I × I, ¬ Solid f p.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae (no_solid hf h)
  filter_upwards [a,prior_response h hf] with p he hp
  intro hi ho
  apply he
  filter_upwards [mass_zero_ae (u:=fun z => f (z,p)) hi,hp] with z hz hz'
  have e : ¬ (inDeg f (z,p.1):ℝ) + outDeg f p < 1 := fun e => by
    have t := hz'.mpr e
    simp [hz] at t
  linarith only [e,ho,(inDeg f (z,p.1)).2.2]

#print axioms no_double_zero
end Colouring.Continuum
