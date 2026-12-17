module

public import ZeroLevel

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

namespace BasePair

lemma side (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    overflow f ≤ overflow (flipOuter f) := by
  let t := lowerCut (flipOuter f)
  have he : (∫ i in Ioi t, wR f i) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    exact fun _ hi => wL_above (flipOuter_alt ha) hi
  have ht := ordered_bottom hf ha h (U := Ioi t) measurableSet_Ioi (test_meas hf ha)
  have ec := charge_value (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h)
  change charge (lowerCut f) (wR f) =
    (lowerCut f:ℝ)*(1-(t:ℝ)) + overflow (flipOuter f) at ec
  rw [he,ec,measureReal_def volume (Ioi t),unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr t.2.2)] at ht
  have ev := charge_value hf ha h
  rw [charge_eq hf ha] at ev
  unfold t at ht
  linarith only [ht,ev]

lemma product (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    overflow f ≤ tailMass f * tailMass (flipOuter f) := by
  have h₁ := flipOuter_meas hf
  have h₂ := flipOuter_alt ha
  have h₃ := flipOuter_minimal hf h
  have ht := ordered_bottom hf ha h (test_meas h₁ h₂) (test_meas hf ha)
  have ec := charge_value h₁ h₂ h₃
  change charge (lowerCut f) (wR f) =
    (lowerCut f:ℝ)*(1-(lowerCut (flipOuter f):ℝ)) + overflow (flipOuter f) at ec
  have ev := charge_value hf ha h
  rw [charge_eq hf ha] at ev
  have eu := charge_eq h₁ h₂
  change charge (lowerCut f) (wR f) = (lowerCut f:ℝ)*volume.real (test (flipOuter f)) -
    ∫ i in test (flipOuter f), wR f i at eu
  obtain ⟨hq,hp,_⟩ := h.cut_bounds hf ha
  have sv := test_size hf ha h (by linarith)
  have su := test_size h₁ h₂ h₃ (show 0 < (lowerCut f:ℝ) by linarith)
  rw [sv,su] at ht
  rw [sv] at ev
  rw [su] at eu
  linarith only [ht,ev,eu]

end BasePair

theorem Selected.overflow_control (a : Selected f) :
    overflow f = overflow (flipOuter f) ∧ overflow f ≤ tailMass f * tailMass (flipOuter f) :=
  ⟨le_antisymm (BasePair.side a.meas a.alt a.min)
    (BasePair.side (flipOuter_meas a.meas) (flipOuter_alt a.alt) (flipOuter_minimal a.meas a.min)),
    BasePair.product a.meas a.alt a.min⟩

end Colouring.Continuum
#print axioms Colouring.Continuum.Selected.overflow_control
