module

public import StrictTopSupport

@[expose] public section


/-!
The complement after reversing every rank. Closed ties for the flipped
rule give a strict response for its dual.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

def invert (p : T) : T := (σ p.1,σ p.2.1,σ p.2.2)
def dualRule (f : Rule) : Rule := fun p => !(f (invert p))

lemma invert_pres : MeasurePreserving invert volume volume :=
  unitInterval.measurePreserving_symm.prod
    (unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm)

variable {f g : Rule}

lemma dual_meas (hf : Measurable f) : Measurable (dualRule f) :=
  (measurable_of_finite Bool.not).comp (hf.comp invert_pres.measurable)

lemma dual_alt (ha : Alternating f) : Alternating (dualRule f) := by
  intro a b c x y z hx hy hz
  have e : f (invert (x,y,z)) ≤ f (invert (a,b,c)) :=
    ha (unitInterval.symm_le_symm.mpr hx) (unitInterval.symm_le_symm.mpr hy)
      (unitInterval.symm_le_symm.mpr hz)
  unfold dualRule
  exact (show ∀ x y : Bool, x ≤ y → (!y) ≤ (!x) by decide) _ _ e

lemma dual_score (hf : Measurable f) :
    agreement volume (dualRule f) = agreement volume f ∧ mean (dualRule f) = 1-mean f := by
  let g : Rule := fun p => !(f p)
  have hg : Measurable g := (measurable_of_finite Bool.not).comp hf
  have e : point (dualRule f) = point g :=
    (decode_point volume unitInterval.measurePreserving_symm hg).2
  have eq : agreement volume g = agreement volume f := by
    unfold agreement
    apply integral_congr_ae
    filter_upwards with x
    simp [edgeValue,g]
  have hm : mean g = 1-mean f := by
    have hc : event g = (event f)ᶜ := by ext x; simp [event,g]
    change volume.real (event g) = 1-volume.real (event f)
    rw [hc,measureReal_compl (event_meas hf),probReal_univ]
  exact ⟨(congrArg Prod.fst e).trans eq,(congrArg Prod.snd e).trans hm⟩

private lemma negmass {u : I → Bool} (hu : Measurable u) :
    (mass (fun z => !(u (σ z))):ℝ) = 1 - (mass u:ℝ) := by
  have hc : {z : I | (!u (σ z)) = true} = σ ⁻¹' ({z : I | u z = true}ᶜ) := by
    ext z; simp
  have m : MeasurableSet {z : I | u z = true} := measurableSet_eq_fun hu measurable_const
  change volume.real {z : I | (!u (σ z)) = true} = 1-volume.real {z | u z = true}
  rw [hc,unitInterval.measurePreserving_symm.measureReal_preimage m.compl.nullMeasurableSet,
    measureReal_compl m,probReal_univ]

lemma inDeg_dual (hf : Measurable f) (p : I × I) :
    (inDeg (dualRule f) p:ℝ) = 1 - (inDeg f (σ p.1,σ p.2):ℝ) :=
  negmass (u:= fun z => f (z,σ p.1,σ p.2)) (hf.comp (measurable_id.prodMk measurable_const))

lemma dual_incident (hf : Measurable f) (p : T) :
    incident (dualRule f) p = 2 - incident f (invert p) := by
  have a : (mass (prior (dualRule f) p):ℝ) = 1 - (mass (prior f (invert p)):ℝ) :=
    inDeg_dual hf _
  have b : (mass (after (dualRule f) p):ℝ) = 1 - (mass (after f (invert p)):ℝ) :=
    negmass (u:=fun z => f (σ p.2.1,σ p.2.2,z)) (hf.comp (by fun_prop))
  unfold incident
  rw [a,b]
  ring

lemma inDeg_mono_ae (e : ∀ᵐ p, f p = true → g p = true) :
    ∀ᵐ p, (inDeg f p:ℝ) ≤ inDeg g p := by
  have w : MeasurePreserving Prod.swap (volume : Measure ((I × I) × I)) volume :=
    Measure.measurePreserving_swap
  have a := w.quasiMeasurePreserving.ae e
  rw [Measure.volume_eq_prod] at a
  filter_upwards [Measure.ae_ae_of_ae_prod a] with p hp
  exact len_ae (A:={l | f (l,p) = true}) (B:={l | g (l,p) = true}) hp

lemma incident_mono_ae (e : ∀ᵐ p, f p = true → g p = true) :
    ∀ᵐ p, incident f p ≤ incident g p := by
  have v : ∀ᵐ p, flipOuter f p = true → flipOuter g p = true :=
    reverse_outer.quasiMeasurePreserving.ae e
  have w : MeasurePreserving (fun p : T => (p.1,p.2.1)) volume volume :=
    measurePreserving_fst.comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc)
  filter_upwards [w.quasiMeasurePreserving.ae (inDeg_mono_ae e),
    (w.comp reverse_outer).quasiMeasurePreserving.ae (inDeg_mono_ae v)] with p hp hq
  exact add_le_add hp hq

theorem dual_flip_response (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ x, dualRule (flipTies f) x = true ↔ incident (dualRule (flipTies f)) x < 1 := by
  have le : ∀ᵐ x : T, f x = true → flipTies f x = true :=
    (flip_bits hf ha h).mono fun _ e hf => e.mpr (Or.inl hf)
  have opt : Optimal 0 (flipTies f) := by
    intro w hw
    have e := h.1 w hw.nullMeasurable
    simp only [point,tilt,zero_mul,flip_score hf ha h] at e ⊢
    exact e
  have u := weak_response (flip_meas hf) opt
  filter_upwards [invert_pres.quasiMeasurePreserving.ae ((incident_mono_ae le).and u)]
    with p hp
  rw [dual_incident (flip_meas hf)]
  change (!(flipTies f (invert p))) = true ↔ _
  cases he : flipTies f (invert p)
  · have e : ¬ incident f (invert p) ≤ 1 := by
      intro hx
      exact Bool.false_ne_true (he.symm.trans (ite_eq_left hx))
    exact iff_of_true rfl (by linarith only [e,hp.1])
  · exact iff_of_false Bool.false_ne_true (by linarith only [hp.2.1 he])

#print axioms dual_flip_response
end Colouring.Continuum
