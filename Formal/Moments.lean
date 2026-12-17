module

public import Selection
public import Tree

@[expose] public section


open MeasureTheory ProbabilityTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def event (f : Rule) : Tree.Event := {x | f x = true}

lemma event_meas {f : Rule} (hf : Measurable f) : MeasurableSet (event f) :=
  measurableSet_eq_fun hf measurable_const

private theorem quad_pres :
    MeasurePreserving (fun x : Fin 4 → I => (x 0,x 1,x 2,x 3))
      (Measure.pi (fun _ : Fin 4 => (volume : Measure I))) volume := by
  let ν := Measure.pi (fun _ : Fin 4 => (volume : Measure I))
  let e (i : Fin 4) (x : Fin 4 → I) := x i
  have he : iIndepFun e ν :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hs (i) : HasLaw (e i) volume ν :=
    (measurePreserving_eval (fun _ : Fin 4 => (volume : Measure I)) i).hasLaw
  have ha := (he.indepFun (show (0:Fin 4) ≠ 1 by decide)).hasLaw_prod (hs 0) (hs 1)
  have hb := (he.indepFun (show (2:Fin 4) ≠ 3 by decide)).hasLaw_prod (hs 2) (hs 3)
  have hp := (he.indepFun_prodMk_prodMk (fun i => measurable_pi_apply i)
    0 1 2 3 (by decide) (by decide) (by decide) (by decide)).hasLaw_prod ha hb
  exact volume_preserving_prodAssoc.comp (hp.measurePreserving (by fun_prop))

theorem agreement_event {f : Rule} (hf : Measurable f) :
    agreement volume f = 1 - 2*mean f + 2*Tree.J (event f) := by
  rw [agreement_eq_probability _ hf]
  let s := event f
  have hs : MeasurableSet s := event_meas hf
  let A : Set Tree.Quad := (univ : Set I) ×ˢ s
  let B := rot ⁻¹' A
  have ha : MeasurableSet A := MeasurableSet.univ.prod hs
  have hb : MeasurableSet B := ha.preimage rot_pres.measurable
  have hd : Disjoint (A ∪ B)ᶜ (both s) :=
    disjoint_left.2 fun _ h hh => h (Or.inl ⟨mem_univ _,hh.2⟩)
  have hboth : B ∩ A = both s := by
    ext x
    simp [A,B,both,rot]
  have eq : {x : Fin 4 → I | f (x 0,x 1,x 2) = f (x 1,x 2,x 3)} =
      (fun x : Fin 4 → I => (x 0,x 1,x 2,x 3)) ⁻¹' ((A ∪ B)ᶜ ∪ both s) := by
    ext x
    simp [A,B,both,rot,left,s,event]
    grind
  have hi := measureReal_union_add_inter (μ := volume) (s := B) ha
  have hB : volume.real B = volume.real A :=
    rot_pres.measureReal_preimage ha.nullMeasurableSet
  have hA : volume.real A = M s := by
    rw [show A = (univ : Set I) ×ˢ s from rfl, vprod, probReal_univ, one_mul, M]
  rw [hboth, union_comm, hB, hA] at hi
  rw [eq, quad_pres.measureReal_preimage
    (((ha.union hb).compl.union (both_meas hs)).nullMeasurableSet),
    measureReal_union hd (both_meas hs), measureReal_compl (ha.union hb), probReal_univ]
  change _ = 1 - 2*M s + 2*volume.real (both s)
  linarith

open Classical in
def decoder (s : Tree.Event) : Rule := fun x => if x ∈ s then true else false

lemma decoder_meas {s : Tree.Event} (hs : MeasurableSet s) : Measurable (decoder s) :=
  Measurable.ite hs measurable_const measurable_const

lemma event_decoder (s : Tree.Event) : event (decoder s) = s := by
  ext; simp [event, decoder]

theorem decoder_score {s : Tree.Event} (hs : MeasurableSet s) :
    agreement volume (decoder s) = 1 - 2*Tree.M s + 2*Tree.J s := by
  rw [agreement_event (decoder_meas hs)]
  change 1 - 2*M (event (decoder s)) + 2*J (event (decoder s)) = _
  rw [event_decoder]

theorem event_score {s : Tree.Event} (hs : MeasurableSet s) :
    1 - 2*Tree.M s + 2*Tree.J s ∈ uniformScores :=
  ⟨decoder s,(decoder_meas hs).nullMeasurable,(decoder_score hs).symm⟩

/-- Selection for the directed objective at any price. -/
theorem price_selection (τ : ℝ) :
    ∃ f : Rule, Measurable f ∧ Alternating f ∧
      ∀ s : Tree.Event, MeasurableSet s →
        τ*M s - J s ≤ τ*M (event f) - J (event f) := by
  obtain ⟨f,hf,ha,h,_⟩ := selection (2-2*τ)
  refine ⟨f,hf,ha,?_⟩
  intro s hs
  have hh := h (decoder s) (decoder_meas hs).nullMeasurable
  simp only [point, tilt, decoder_score hs, agreement_event hf] at hh
  change 1 - 2*M (event f) + 2*J (event f) + (2-2*τ)*(M (event f)-1/2) ≤
    1 - 2*M s + 2*J s + (2-2*τ)*(M (event (decoder s))-1/2) at hh
  rw [event_decoder] at hh
  linarith

end Colouring.Continuum
#print axioms Colouring.Continuum.price_selection
