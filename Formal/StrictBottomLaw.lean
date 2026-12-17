module

public import StrictBottomIntegral

@[expose] public section


/-!
Z04. The bottom excess as a product of the two opposite generalized
inverse traces. Atom conventions are built into the closed rectangles.
-/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma unit_len (a b : I) : volume.real (Icc a b) = max ((b:ℝ)-a) 0 := by
  rw [measureReal_def,unitInterval.volume_Icc]
  rcases le_total (a:ℝ) b with h|h
  · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr h),max_eq_left (sub_nonneg.mpr h)]
  · rw [ENNReal.ofReal_of_nonpos (sub_nonpos.mpr h),ENNReal.toReal_zero,
      max_eq_right (sub_nonpos.mpr h)]

theorem bottom_inverse_integral (ha : Alternating f) :
    (∫ p, excessBottom f p) = ∫ s, inverseTrace f s * inverseTrace (flipOuter f) (σ s) := by
  let S := {x : I × (I × I) | upperTrace (flipOuter f) x.2.1 ≤ σ x.1 ∧
    upperTrace f x.2.2 ≤ x.1}
  have mr := (upperTrace_mono (flipOuter_alt ha)).measurable
  have ml := (upperTrace_mono ha).measurable
  have ms : MeasurableSet S :=
    (measurableSet_le (f:=fun x : T => upperTrace (flipOuter f) x.2.1) (g:=fun x => σ x.1) (mr.comp measurable_snd.fst)
      (unitInterval.measurable_symm.comp measurable_fst)).inter
        (measurableSet_le (f:=fun x : T => upperTrace f x.2.2) (g:=fun x => x.1) (ml.comp measurable_snd.snd) measurable_fst)
  let g := S.indicator (1:T → ℝ)
  have ig : Integrable g volume := (integrable_const 1).indicator ms
  rw [Measure.volume_eq_prod] at ig
  have e : (∫ p, excessBottom f p) = ∫ p, ∫ s : I, g (s,p) := by
    apply integral_congr_ae
    filter_upwards with p
    have u : (fun s => g (s,p)) =
        (Icc (upperTrace f p.2) (σ (upperTrace (flipOuter f) p.1))).indicator (1:I → ℝ) := by
      funext s
      have e : upperTrace (flipOuter f) p.1 ≤ σ s ↔ s ≤ σ (upperTrace (flipOuter f) p.1) := by
        rw [← unitInterval.symm_le_symm,unitInterval.symm_symm]
      simp [g,S,indicator,e,and_comm]
    rw [u,integral_indicator_one measurableSet_Icc,unit_len]
    unfold excessBottom
    change max _ _ = max (1-(upperTrace (flipOuter f) p.1:ℝ)-upperTrace f p.2) 0
    congr 1; ring
  rw [e,← integral_integral_swap (f:=fun s p => g (s,p)) ig]
  apply integral_congr_ae
  filter_upwards with s
  let A := {i : I | upperTrace (flipOuter f) i ≤ σ s}
  let B := {i : I | upperTrace f i ≤ s}
  have ma : MeasurableSet A := measurableSet_le mr measurable_const
  have mb : MeasurableSet B := measurableSet_le ml measurable_const
  change (∫ p, (A ×ˢ B).indicator (1:I × I → ℝ) p) = volume.real B*volume.real A
  rw [integral_indicator_one (ma.prod mb),Tree.vprod,mul_comm]

theorem bottom_law (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    1-mean f-2*agreement volume f =
      ∫ s, inverseTrace f s * inverseTrace (flipOuter f) (σ s) :=
  (bottom_excess hf ha h).trans (bottom_inverse_integral ha)

theorem cut_sum_lt_one (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hj : 0 < 1-mean f-2*agreement volume f) :
    (lowerCut f:ℝ) + lowerCut (flipOuter f) < 1 := by
  by_contra! h'
  rw [bottom_excess hf ha h] at hj
  apply hj.ne'
  apply integral_eq_zero_of_ae
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (volume.ae_ne (0:I)), (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
        (volume.ae_ne (0:I))] with p hx hy
  have l : (lowerCut f:ℝ) ≤ upperTrace f p.2 := lowerCut_le_upperTrace f
    (lt_of_le_of_ne p.2.2.1 (Ne.symm hy))
  have r : (lowerCut (flipOuter f):ℝ) ≤ upperTrace (flipOuter f) p.1 :=
    lowerCut_le_upperTrace _ (lt_of_le_of_ne p.1.2.1 (Ne.symm hx))
  exact max_eq_right (by linarith only [h',l,r])

#print axioms bottom_law
#print axioms cut_sum_lt_one
end Colouring.Continuum
