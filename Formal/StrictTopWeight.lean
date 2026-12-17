module

public import StrictTopDual
public import StrictBottomLaw

@[expose] public section


/-! Z04. Upper inverse comparison and the bottom weights of the dual. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

def upperGain (f : Rule) (p : I × I) :=
  max (inverseD f p.1 + inverseN f p.2 - 1) 0

def upperExcess (f : Rule) (p : I × I) :=
  max (inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 - 1) 0

lemma flip_commute (f : Rule) : flipTies (flipOuter f) = flipOuter (flipTies f) := by
  funext p
  simp only [flipTies,flipOuter_incident]
  rfl

lemma flip_inverseN (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    ∀ᵐ y : I, inverseN (flipTies f) y ≤ inverseN f y ∧
      (∀ x : I, x < 1 → 1 < inverseD f x + inverseN f y →
        inverseN f y = inverseN (flipTies f) y) := by
  have e := flip_inverseD (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h)
  rw [flip_commute] at e
  filter_upwards [e] with y hy
  exact ⟨hy.1,fun x hx he => hy.2 x hx (by rwa [add_comm] at he)⟩

theorem upper_gain_eq (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    upperGain (flipTies f) =ᵐ[volume] upperExcess f := by
  have l := ((flip_inverseD hf ha h).and (volume.ae_ne (1:I))).and (inverseD_ae ha)
  have r := ((flip_inverseN hf ha h).and (volume.ae_ne (1:I))).and (inverseD_ae (flipOuter_alt ha))
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae l,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae r]
    with p hl hr
  have e : inverseN f p.2 = inverseTrace (flipOuter f) p.2 := hr.2
  rw [upperGain,upperExcess,← hl.2,← e]
  rcases le_or_gt (inverseD f p.1 + inverseN f p.2) 1 with h'|h'
  · rw [max_eq_right (sub_nonpos.mpr ((add_le_add hl.1.1.1 hr.1.1.1).trans h')),
      max_eq_right (sub_nonpos.mpr h')]
  · rw [← hl.1.1.2 _ (lt_of_le_of_ne p.2.2.2 hr.1.2) h',
      ← hr.1.1.2 _ (lt_of_le_of_ne p.1.2.2 hl.1.2) h']

lemma dual_wL (hf : Measurable f) (ha : Alternating f) {i : I} (hi : 0 < i) :
    wL (dualRule f) i = inverseN f (σ i) := by
  have m : MeasurableSet {z | (i,z) ∈ leftLow (dualRule f)} :=
    (leftLow_meas (dual_meas hf) (dual_alt ha)).preimage (measurable_const.prodMk measurable_id)
  have b : MeasurableSet {z | (inDeg f (σ i,z):ℝ) = 0} :=
    measurableSet_eq_fun
      ((inDeg_meas hf).subtype_val.comp (measurable_const.prodMk measurable_id)) measurable_const
  have e : {z | (i,z) ∈ leftLow (dualRule f)} =
      σ ⁻¹' {z | (inDeg f (σ i,z):ℝ) = 0} := by
    ext z
    simp only [mem_ofPred_eq,mem_preimage,in_full_iff (dual_meas hf) (dual_alt ha) hi,
      inDeg_dual hf]
    constructor <;> intro e <;> linarith
  change (∫ y, {z | (i,z) ∈ leftLow (dualRule f)}.indicator (1:I → ℝ) y) = _
  rw [integral_indicator_one m,e,unitInterval.measurePreserving_symm.measureReal_preimage
    b.nullMeasurableSet]
  rfl

lemma dual_weights (hf : Measurable f) (ha : Alternating f) :
    (∫ p : I × I, max (wL (dualRule f) p.2 + wR (dualRule f) p.1 - 1) 0) =
    ∫ p, upperGain f p := by
  have w : MeasurePreserving (fun p : I × I => (σ p.1,σ p.2)) volume volume :=
    unitInterval.measurePreserving_symm.prod unitInterval.measurePreserving_symm
  have r : Measurable (fun p : I × I => max (wL (dualRule f) p.2 + wR (dualRule f) p.1 - 1) 0) :=
    (((wL_meas (dual_meas hf) (dual_alt ha)).comp measurable_snd).add
      ((wR_meas (dual_meas hf) (dual_alt ha)).comp measurable_fst) |>.sub measurable_const).max
        measurable_const
  rw [← w.map_eq,integral_map w.aemeasurable r.aestronglyMeasurable,w.map_eq]
  apply integral_congr_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (volume.ae_ne (1:I)),(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
      (volume.ae_ne (1:I))] with p hx hy
  have pos (i : I) (hi : i ≠ 1) : 0 < σ i :=
    show (0:ℝ) < 1-(i:ℝ) from sub_pos.mpr (lt_of_le_of_ne i.2.2 (fun h => hi (Subtype.ext h)))
  have z : wR (dualRule f) (σ p.1) = inverseD f (σ (σ p.1)) :=
    dual_wL (flipOuter_meas hf) (flipOuter_alt ha) (pos p.1 hx)
  simp only [dual_wL hf ha (pos p.2 hy),z,unitInterval.symm_symm,upperGain,add_comm]

#print axioms upper_gain_eq
#print axioms dual_weights
end Colouring.Continuum
