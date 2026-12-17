module

public import StrictFlip

@[expose] public section


/-!
Z02. Mean increase from switching the whole tie set. The endpoint
quantities here are expressed directly as lengths of degree sections.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def inBand (f : Rule) (a : ℝ) (s : I) := volume.real {l : I | (inDeg f (l,s):ℝ) = a}
def outBand (f : Rule) (b : ℝ) (s : I) := volume.real {r : I | (outDeg f (s,r):ℝ) = b}
def meeting (f : Rule) (a b : ℝ) :=
  {x : T | (inDeg f (x.1,x.2.1):ℝ) = a ∧ (outDeg f x.2:ℝ) = b}

variable {f : Rule}

lemma meeting_meas (hf : Measurable f) (a b : ℝ) : MeasurableSet (meeting f a b) := by
  have e : Measurable (fun x : T => (x.1,x.2.1)) := by fun_prop
  exact (measurableSet_eq_fun ((inDeg_meas hf).subtype_val.comp e) measurable_const).inter
    (measurableSet_eq_fun ((outDeg_meas hf).subtype_val.comp measurable_snd) measurable_const)

lemma centerFirst : MeasurePreserving (fun x : T => (x.2.1,x.1,x.2.2)) volume volume :=
  volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
    (MeasurePreserving.id volume)).comp
      (MeasurePreserving.symm MeasurableEquiv.prodAssoc volume_preserving_prodAssoc))

lemma meeting_mass (hf : Measurable f) (a b : ℝ) :
    volume.real (meeting f a b) = ∫ s, inBand f a s * outBand f b s := by
  let V := (fun x : T => (x.2.1,x.1,x.2.2)) ⁻¹' meeting f a b
  have mv : MeasurableSet V := (meeting_meas hf a b).preimage centerFirst.measurable
  have hv : volume.real V = volume.real (meeting f a b) :=
    centerFirst.measureReal_preimage (meeting_meas hf a b).nullMeasurableSet
  have int : Integrable (V.indicator (1:T → ℝ)) volume := (integrable_const 1).indicator mv
  rw [← hv,← integral_indicator_one mv]
  rw [Measure.volume_eq_prod] at int ⊢
  rw [integral_prod _ int]
  apply integral_congr_ae
  filter_upwards with s
  let A := {l : I | (inDeg f (l,s):ℝ) = a}
  let B := {r : I | (outDeg f (s,r):ℝ) = b}
  have ma : MeasurableSet A := measurableSet_eq_fun
    ((inDeg_meas hf).subtype_val.comp (measurable_id.prodMk measurable_const)) measurable_const
  have mb : MeasurableSet B := measurableSet_eq_fun
    ((outDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id)) measurable_const
  change (∫ p, (A ×ˢ B).indicator (1 : I × I → ℝ) p) = volume.real A * volume.real B
  rw [integral_indicator_one (ma.prod mb), Tree.vprod]

theorem flip_increase (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    mean (flipTies f) - mean f =
      (∫ s, inBand f 1 s * outBand f 0 s) + (∫ s, inBand f 0 s * outBand f 1 s) := by
  have e : {x | incident f x = 1} =ᵐ[volume] meeting f 1 0 ∪ meeting f 0 1 := by
    filter_upwards [endpoint_ties hf ha (minimal_best hf h)] with x hx
    refine ⟨hx,?_⟩
    change ((_ = (1:ℝ) ∧ _ = (0:ℝ)) ∨ (_ = (0:ℝ) ∧ _ = (1:ℝ))) →
      (inDeg f (x.1,x.2.1):ℝ) + outDeg f x.2 = 1
    rintro (⟨a,b⟩|⟨a,b⟩) <;> rw [a,b] <;> norm_num
  have hd : Disjoint (meeting f 1 0) (meeting f 0 1) := by
    apply disjoint_left.mpr
    intro x h₁ h₂
    exact one_ne_zero (h₁.1.symm.trans h₂.1)
  rw [flip_mean hf h,measureReal_congr e,measureReal_union hd (meeting_meas hf 0 1),
    meeting_mass hf,meeting_mass hf]

#print axioms flip_increase
end Colouring.Continuum
