module

public import StrictDegrees

@[expose] public section

/-!
Z02. The full tie set is isolated up to a null set. The shared pair
would have both degrees zero.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

variable {f : Rule}

theorem minimal_best (hf : Measurable f) (h : Minimal 0 f) : Best 1 (event f) := by
  intro s hs
  have e := h.1 (decoder s) (decoder_meas hs).nullMeasurable
  simp only [point,tilt,decoder_score hs,agreement_event hf] at e
  change 1*M s-J s ≤ 1*mean f-J (event f)
  linarith only [e]

private theorem full_bits {u : I × I → I → Bool}
    (hu : Measurable (fun p : (I × I) × I => u p.1 p.2)) :
    ∀ᵐ p : (I × I) × I, (mass (u p.1):ℝ) = 1 → u p.1 p.2 = true := by
  have hm : Measurable (fun p : (I × I) × I => (mass (u p.1):ℝ)) := (((mass_meas (f:=u) hu).subtype_val).comp measurable_fst)
  have e : MeasurableSet {p : (I × I) × I | (mass (u p.1):ℝ) = 1 → u p.1 p.2 = true} := by
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun hm measurable_const).compl.union
      (measurableSet_eq_fun hu measurable_const)
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae e]
  filter_upwards with p
  by_cases eq : (mass (u p):ℝ) = 1
  · have m : Measurable (u p) := hu.comp (measurable_const.prodMk measurable_id)
    exact (mass_one_ae m eq).mono fun _ hz _ => hz
  · exact Eventually.of_forall fun _ h => (eq h).elim

theorem pair_bits (hf : Measurable f) :
    ∀ᵐ x : T, ((inDeg f x.2:ℝ) = 1 → f x = true) ∧
      ((outDeg f (x.1,x.2.1):ℝ) = 1 → f x = true) := by
  have a : MeasurePreserving Prod.swap (volume : Measure T) volume :=
    Measure.measurePreserving_swap
  have b : MeasurePreserving (fun x : T => ((x.1,x.2.1),x.2.2)) volume volume :=
    MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc
  have e := full_bits (u:=fun p z => f (z,p)) (hf.comp measurable_swap)
  have e' := full_bits (u:=fun p z => f (p.1,p.2,z)) (hf.comp (by fun_prop))
  exact (a.quasiMeasurePreserving.ae e).and (b.quasiMeasurePreserving.ae e')

theorem quadTriple (i : Fin 4) : MeasurePreserving (fun x : Q =>
    (x (i.succAbove 0),x (i.succAbove 1),x (i.succAbove 2))) volume volume :=
  triple_pres.comp (measurePreserving_snd.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => I) i))

theorem window_ae {p : T → Prop} (hp : ∀ᵐ x, p x) :
    ∀ᵐ x : Q, p (x 0,x 1,x 2) ∧ p (x 1,x 2,x 3) :=
  ((quadTriple 3).quasiMeasurePreserving.ae hp).and
    ((quadTriple 0).quasiMeasurePreserving.ae hp)

theorem no_adjacent_ties (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x : Q, incident f (x 0,x 1,x 2) = 1 → incident f (x 1,x 2,x 3) ≠ 1 := by
  have e := strict_response hf h
  norm_num at e
  have hz : ∀ᵐ x : T, (inDeg f x.2:ℝ) = 0 → (outDeg f x.2:ℝ) ≠ 0 :=
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae (no_double_zero hf h)
  have he := endpoint_ties hf ha (minimal_best hf h)
  filter_upwards [window_ae hz,window_ae he,window_ae e,window_ae (pair_bits hf)]
    with x hzero hend hresp hbit
  intro hl hr
  have u : f (x 0,x 1,x 2) ≠ true := fun hu => (hresp.1.mp hu).ne hl
  have v : f (x 1,x 2,x 3) ≠ true := fun hv => (hresp.2.mp hv).ne hr
  apply hzero.1
  · exact ((hend.2 hr).resolve_left (fun h => u (hbit.1.1 h.1))).1
  · exact ((hend.1 hl).resolve_right (fun h => v (hbit.2.2 h.2))).2

#print axioms no_adjacent_ties
end Colouring.Continuum
