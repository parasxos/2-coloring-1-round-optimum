module

public import StrictFlipResult
public import Target
public import TreeNovel

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum
open Colouring.Tree

variable {f : Rule}

theorem Minimal.score (h : Minimal 0 f) (hf : Measurable f) :
    agreement volume f = completedIidOptimum (volume : Measure I) := by
  suffices hh : IsLeast uniformScores (agreement volume f) from hh.csInf_eq.symm
  refine ⟨⟨f,hf.nullMeasurable,rfl⟩,?_⟩
  rintro p ⟨g,hg,rfl⟩
  simpa only [tilt,point,zero_mul,add_zero] using h.1 g hg

theorem Minimal.half (h : Minimal 0 f) (hf : Measurable f) : mean f ≤ 1/2 := by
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
  have h0 := h.2 g hg.nullMeasurable (by simp [tilt,point,he])
  linarith

theorem Minimal.bottom_gain (h : Minimal 0 f) (hf : Measurable f) :
    0.01768 < 1 - mean f - 2*agreement volume f := by
  rw [h.score hf]
  linarith [h.half hf,tree_upper_bound,treeValue_bounds.2]

end Colouring.Continuum
#print axioms Colouring.Continuum.Minimal.bottom_gain
