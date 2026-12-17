module

public import Rare
public import ZeroMean

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

/-- Z01. A center-only insertion into the complement of an optimizer
bounds the mean from below. No optimality among center-only rules is used. -/
theorem Minimal.top_nonneg {f : Rule} (h : Minimal 0 f) (hf : Measurable f) :
    0 ≤ mean f - 2*agreement volume f := by
  let g : Rule := fun p => !(f p)
  have hg : Measurable g := (measurable_of_finite Bool.not).comp hf
  have he : agreement volume g = agreement volume f := by
    unfold agreement
    apply integral_congr_ae
    filter_upwards with x
    simp [edgeValue,g]
  have hm : mean g = 1 - mean f := by
    have hc : event g = (event f)ᶜ := by
      ext x
      simp [event,g]
    change volume.real (event g) = 1 - volume.real (event f)
    rw [hc,measureReal_compl (event_meas hf),probReal_univ]
  have ho : Best 1 (event g) := by
    intro w hw
    have hi := h.1 _ (decoder_meas hw).nullMeasurable
    simp only [point,tilt,zero_mul,add_zero,decoder_score hw] at hi
    rw [← he,agreement_event hg] at hi
    change 1*M w-J w ≤ 1*mean g-J (event g)
    linarith
  have hc : 1 ≤ 3*mean g-4*J (event g) := Novel.center_trial (event_meas hg) ho
  linarith only [hm,he,agreement_event hg,hc]

end Colouring.Continuum
#print axioms Colouring.Continuum.Minimal.top_nonneg
