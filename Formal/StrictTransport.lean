module

public import Selection

@[expose] public section


/-!
D03. Use one and the same measurable decoder on each input seed.
The decoder may return a rank with a discrete mark, a continuously marked
rank, or a label distributed according to a reweighted standard Borel law.
The two overlapping windows share the actual decoded values.
-/

open MeasureTheory
open scoped unitInterval
noncomputable section

namespace Colouring.Continuum

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

def iidPoint (f : X × X × X → Bool) : ℝ × ℝ :=
  (agreement μ f, (μ.prod (μ.prod μ)).real {x | f x = true})

def decode (g : I → X) (f : X × X × X → Bool) : Rule :=
  fun x => f (g x.1, g x.2.1, g x.2.2)

variable [IsProbabilityMeasure μ]

theorem decode_point {g : I → X} (hg : MeasurePreserving g volume μ)
    {f : X × X × X → Bool} (hf : Measurable f) :
    Measurable (decode g f) ∧ point (decode g f) = iidPoint μ f := by
  have ht := hg.prod (hg.prod hg)
  have he := measurePreserving_pi (fun _ : Fin 4 => volume) (fun _ => μ)
    (f:=fun _ => g) (fun _ => hg)
  have hd : Measurable (decode g f) := hf.comp ht.measurable
  refine ⟨hd,Prod.ext ?_ ?_⟩
  · change agreement volume (decode g f) = agreement μ f
    rw [agreement_eq_probability volume hd, agreement_eq_probability μ hf]
    have hm : MeasurableSet {x : Fin 4 → X | f (x 0,x 1,x 2) = f (x 1,x 2,x 3)} :=
      measurableSet_eq_fun (hf.comp (by fun_prop)) (hf.comp (by fun_prop))
    exact he.measureReal_preimage hm.nullMeasurableSet
  · have hm : MeasurableSet {x | f x = true} := measurableSet_eq_fun hf measurable_const
    exact ht.measureReal_preimage hm.nullMeasurableSet

variable [StandardBorelSpace X]

theorem iid_decoder : ∃ g : I → X, MeasurePreserving g volume μ := by
  letI : Nonempty X := nonempty_of_isProbabilityMeasure μ
  obtain ⟨g,hg,h⟩ := μ.exists_measurable_map_eq
  exact ⟨g,hg,h⟩

theorem iid_realization {f : X × X × X → Bool} (hf : NullMeasurable f (μ.prod (μ.prod μ))) :
    ∃ u : Rule, Measurable u ∧ point u = iidPoint μ f := by
  obtain ⟨g,hg⟩ := iid_decoder μ
  have h := hf.aemeasurable
  obtain ⟨hd,he⟩ := decode_point μ hg h.measurable_mk
  refine ⟨_,hd,he.trans (Prod.ext ?_ ?_)⟩
  · exact (integral_congr_ae (edgeValue_congr_ae μ h.ae_eq_mk)).symm
  · exact measureReal_congr (h.ae_eq_mk.symm.mono (by intro x hx; simp [hx]))

omit [StandardBorelSpace X] [IsProbabilityMeasure μ] in
theorem iidPoint_uniform (f : Rule) : iidPoint volume f = point f := rfl

/-- Selection against all standard Borel iid laws at once. In particular
the tie breaker still applies when a competing rule uses shared marks. -/
theorem marked_selection (t : ℝ) :
    ∃ g : Rule, Measurable g ∧ Alternating g ∧
      ∀ {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]
        (ν : Measure Y) [IsProbabilityMeasure ν] {f : Y × Y × Y → Bool},
        NullMeasurable f (ν.prod (ν.prod ν)) →
        tilt t (point g) ≤ tilt t (iidPoint ν f) ∧
        (tilt t (iidPoint ν f) = tilt t (point g) → mean g ≤ (iidPoint ν f).2) := by
  obtain ⟨g,hg,ha,h₁,h₂⟩ := selection t
  refine ⟨g,hg,ha,?_⟩
  intro Y _ _ ν _ f hf
  obtain ⟨u,hu,he⟩ := iid_realization ν hf
  rw [← he]
  exact ⟨h₁ u hu.nullMeasurable,h₂ u hu.nullMeasurable⟩

#print axioms iid_realization
#print axioms marked_selection

end Colouring.Continuum
