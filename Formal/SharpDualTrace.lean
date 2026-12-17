module

public import SharpProjectionData

@[expose] public section


/-! P06. The reversed complement must be taken after adding all
the tied zeros. Its traces are identified almost everywhere without
selecting any representative on a jump. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

def dualSwap (f : Rule) := flipOuter (dualRule (flipTies f))

variable {f : Rule}

lemma dualSwap_meas (hf : Measurable f) : Measurable (dualSwap f) :=
  flipOuter_meas (dual_meas (flip_meas hf))

lemma dualSwap_alt (ha : Alternating f) : Alternating (dualSwap f) :=
  flipOuter_alt (dual_alt (flip_alt ha))

lemma dualSwap_flip (f : Rule) : dualSwap (flipOuter f) = flipOuter (dualSwap f) := by
  unfold dualSwap
  rw [flip_commute]
  rfl

lemma dualSwap_response (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ p, dualSwap f p = true ↔ incident (dualSwap f) p < 1 :=
  flipOuter_response (dual_flip_response hf ha h)

lemma dualSwap_threshold (hf : Measurable f) (x y : I) :
    (threshold (dualSwap f) (x,y):ℝ) = 1-(threshold (flipTies f) (σ y,σ x):ℝ) := by
  let S := {z | flipTies f (σ y,z,σ x) = true}
  have hm : MeasurableSet S := (event_meas (flip_meas hf)).preimage
    (show Measurable fun z => (σ y,z,σ x) by fun_prop)
  have he : {z | dualSwap f (x,z,y) = true} = σ ⁻¹' Sᶜ := by
    ext z
    change (!(flipTies f (σ y,σ z,σ x))) = true ↔ flipTies f (σ y,σ z,σ x) ≠ true
    simp
  change volume.real {z | dualSwap f (x,z,y) = true} = 1-volume.real S
  rw [he,unitInterval.measurePreserving_symm.measureReal_preimage hm.compl.nullMeasurableSet,
    measureReal_compl hm,probReal_univ]

lemma lower_inverse_le (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ y, (lowerTrace f y:ℝ) ≤ inverseTrace f y := by
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae (trace_pair hf ha h)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he] with y hy
  have hs : Iio (lowerTrace f y) ≤ᵐ[volume] {x | upperTrace f x ≤ y} :=
    hy.mono fun _ hx => hx.1
  have hu := len_ae hs
  rw [measureReal_def volume (Iio _),unitInterval.volume_Iio,
    ENNReal.toReal_ofReal (lowerTrace f y).2.1] at hu
  exact hu

lemma dualSwap_upper (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ y, (upperTrace (dualSwap f) (σ y):ℝ) = 1-inverseTrace f y := by
  have mp : MeasurePreserving (Prod.swap : I × I → I × I) volume volume :=
    Measure.measurePreserving_swap
  have he := mp.quasiMeasurePreserving.ae (flip_threshold hf ha h)
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,lower_inverse_le hf ha h] with y hy hl
  have hcut : (0:I) < lowerCut (flipOuter f) :=
    show (0:ℝ) < _ by linarith only [(h.cut_bounds hf ha).2.1]
  have hw (z : I) (hz : z < lowerCut (flipOuter f)) (hh :
      (threshold (flipTies f) (z,y):ℝ) = max (threshold f (z,y):ℝ)
        (max (inverseTrace f y) (inverseTrace (flipOuter f) z))) :
      (threshold (dualSwap f) (σ y,σ z):ℝ) = 1 - max (threshold f (z,y):ℝ) (inverseTrace f y) := by
    have hu : inverseTrace (flipOuter f) z = 0 := inverse_zero hz
    rw [dualSwap_threshold hf,unitInterval.symm_symm,unitInterval.symm_symm,hh,hu,
      max_eq_left (show 0 ≤ inverseTrace f y from measureReal_nonneg)]
  let c : I := ⟨1-inverseTrace f y,sub_nonneg.mpr measureReal_le_one,
    sub_le_self _ measureReal_nonneg⟩
  apply le_antisymm
  · change upperTrace (dualSwap f) (σ y) ≤ c
    apply iSup_le; intro i; apply iSup_le; intro hi
    have hp : (0:I) < σ i := show (0:ℝ) < 1-(i:ℝ) from sub_pos.mpr hi
    obtain ⟨z,hz,hz'⟩ := low_hit (lt_min hp hcut) hy
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz.2
    have hu : i ≤ σ z := by
      rw [← unitInterval.symm_le_symm,unitInterval.symm_symm]
      exact h₁.le
    refine le_trans (threshold_mono (dualSwap_alt ha)
      (show (σ y,i) ≤ (σ y,σ z) from ⟨le_rfl,hu⟩)) ?_
    change (threshold (dualSwap f) (σ y,σ z):ℝ) ≤ 1 - inverseTrace f y
    rw [hw z h₂ hz']
    exact sub_le_sub_left (le_max_right _ _) _
  · by_contra! h'
    have h₀ : lowerTrace f y < σ (upperTrace (dualSwap f) (σ y)) :=
      show (lowerTrace f y:ℝ) < 1-(upperTrace (dualSwap f) (σ y):ℝ) by linarith only [h',hl]
    obtain ⟨w,hw'⟩ := iInf_lt_iff.mp h₀
    obtain ⟨hw₁,hw₂⟩ := iInf_lt_iff.mp hw'
    obtain ⟨z,hz,hz'⟩ := low_hit (lt_min hw₁ hcut) hy
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hz.2
    have hu : σ z < 1 := show 1 - (z:ℝ) < 1 from sub_lt_self _ hz.1
    have hn : (threshold (dualSwap f) (σ y,σ z):ℝ) ≤ upperTrace (dualSwap f) (σ y) :=
      threshold_le_upperTrace _ _ hu
    rw [hw z h₂ hz'] at hn
    have h₃ : (threshold f (z,y):ℝ) < 1-(upperTrace (dualSwap f) (σ y):ℝ) :=
      (threshold_mono ha (show (z,y) ≤ (w,y) from ⟨h₁.le,le_rfl⟩)).trans_lt hw₂
    exact hn.not_gt (lt_sub_comm.mpr (max_lt h₃ (lt_sub_comm.mp h')))

#print axioms dualSwap_upper
end Colouring.Continuum
