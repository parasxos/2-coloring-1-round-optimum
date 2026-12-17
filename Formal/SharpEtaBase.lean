module

public import SharpSplitPenalty

@[expose] public section


/-! The first ingredient of the extra-strip test in alt-contact (2).
For a low third label, a one at a positive center and a left
label below t requires the missing width at that label to exceed d.
Integrate before invoking the all-incoming ordered trial. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open Colouring.Tree

variable {f : Rule} {τ : ℝ}

theorem Onset.low_incoming (o : Onset τ f) :
    let t := (lowerCut (flipOuter f):ℝ)
    let d := 1-τ
    let B := area (flipOuter f)
    ∀ᵐ i : I, i < lowerCut f → ∀ z : I, 0 < z →
      t-d-B/d ≤ τ-Tree.incoming (event f) (z,i) := by
  let t := lowerCut (flipOuter f)
  let d := 1-τ
  have hd : 0 < d := sub_pos.mpr o.lt
  have he : ∀ᵐ p : I × I, 0 < threshold f (p.2,p.1) ↔ wL f p.1 + wR f p.2 < τ :=
    (show MeasurePreserving (Prod.swap : I × I → I × I) volume volume from
      Measure.measurePreserving_swap).quasiMeasurePreserving.ae (low_sign o.meas o.alt o.response)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,o.inner_caps.1] with i hi hi'
  intro h z hz
  let S := {x : I | (x,z,i) ∈ event f}
  have hm : MeasurableSet S := (event_meas o.meas).preimage
    (measurable_id.prodMk measurable_const)
  have hw := width_int (flipOuter_meas o.meas) (flipOuter_alt o.alt)
  have hb : (∫ x, S.indicator (fun _ => d) x) ≤
      ∫ x, (Ici t).indicator (fun _ => d) x + (Iio t).indicator (width (flipOuter f)) x := by
    refine integral_mono_ae ((integrable_const d).indicator hm)
      (((integrable_const d).indicator measurableSet_Ici).add (hw.indicator measurableSet_Iio)) ?_
    filter_upwards [hi] with x hx
    by_cases hxt : x < t
    · rw [indicator_of_mem (show x ∈ Iio t from hxt),
        indicator_of_notMem (show x ∉ Ici t from hxt.not_ge),zero_add]
      by_cases hxs : x ∈ S
      · rw [indicator_of_mem hxs]
        have h' := hx.mp (threshold_pos o.alt hz (show f (x,z,i) = true from hxs))
        rw [wR_eq] at h'
        have hh := hi' h
        unfold width at hh ⊢
        unfold d
        linarith only [h',hh]
      · rw [indicator_of_notMem hxs]
        exact o.widths.2.1 _
    · rw [indicator_of_mem (show x ∈ Ici t from le_of_not_gt hxt),
        indicator_of_notMem (show x ∉ Iio t from hxt),add_zero]
      by_cases hxs : x ∈ S
      · rw [indicator_of_mem hxs]
      · rw [indicator_of_notMem hxs]
        exact hd.le
  rw [integral_indicator hm,setIntegral_const,smul_eq_mul,integral_add
    ((integrable_const d).indicator measurableSet_Ici) (hw.indicator measurableSet_Iio),
    integral_indicator measurableSet_Ici,setIntegral_const,smul_eq_mul,integral_indicator measurableSet_Iio,
    measureReal_def volume (Ici t),unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2)] at hb
  have ht : volume.real S - (1-(t:ℝ)) ≤ area (flipOuter f)/d := by
    rw [le_div_iff₀ hd]
    unfold area
    unfold t at hb ⊢
    linarith only [hb]
  change (t:ℝ) - (1-τ) - area (flipOuter f)/d ≤ τ - volume.real S
  linarith only [ht]

#print axioms Onset.low_incoming
end Colouring.Continuum
