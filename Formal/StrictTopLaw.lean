module

public import StrictTopIntegral

@[expose] public section

/-! Z04. Integrate the upper excess in the auxiliary rank. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

private lemma lower_overlap {A B : Set I} (ha : IsLowerSet A) (hb : IsLowerSet B)
    (mb : MeasurableSet B) :
    volume.real (A ∩ (σ ⁻¹' B)) = max (volume.real A + volume.real B - 1) 0 := by
  let C := (σ ⁻¹' B)ᶜ
  have mc : MeasurableSet C := (mb.preimage unitInterval.measurable_symm).compl
  have le : IsLowerSet C := by
    intro x y hy hx he
    exact hx (hb (unitInterval.symm_le_symm.mpr hy) he)
  have e : volume.real C = 1-volume.real B := by
    rw [show C = (σ ⁻¹' B)ᶜ from rfl,measureReal_compl (mb.preimage unitInterval.measurable_symm),
      probReal_univ,unitInterval.measurePreserving_symm.measureReal_preimage mb.nullMeasurableSet]
  have eq : A ∩ (σ ⁻¹' B) = A \ C := by ext; simp [C]
  rw [eq]
  by_cases h : A ⊆ C
  · have u := measureReal_mono (μ:=volume) h
    rw [sdiff_eq_empty.mpr h,measureReal_empty,max_eq_right (by linarith only [e,u] :
      volume.real A + volume.real B - 1 ≤ 0)]
  · obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp h
    have q : C ⊆ A := by
      intro y hy
      rcases le_total x y with hxy|hyx
      · exact (hx' (le hxy hy)).elim
      · exact ha hyx hx
    have v := measureReal_mono (μ:=volume) q
    rw [measureReal_sdiff q mc,max_eq_left (by linarith only [e,v] :
      0 ≤ volume.real A + volume.real B - 1)]
    linarith only [e]

variable {f : Rule}

theorem top_inverse_integral (ha : Alternating f) :
    (∫ p, upperExcess f p) =
      ∫ s, (1-(upperTrace f s:ℝ))*(1-(upperTrace (flipOuter f) (σ s):ℝ)) := by
  let S := {x : I × (I × I) | upperTrace f x.1 ≤ x.2.1 ∧
    upperTrace (flipOuter f) (σ x.1) ≤ x.2.2}
  have mr := upperTrace_mono (flipOuter_alt ha)
  have ml := upperTrace_mono ha
  have ms : MeasurableSet S :=
    (measurableSet_le (f:=fun x : T => upperTrace f x.1) (g:=fun x => x.2.1)
      (ml.measurable.comp measurable_fst) measurable_snd.fst).inter
      (measurableSet_le (f:=fun x : T => upperTrace (flipOuter f) (σ x.1)) (g:=fun x => x.2.2)
        (mr.measurable.comp (unitInterval.measurable_symm.comp measurable_fst)) measurable_snd.snd)
  let g := S.indicator (1:T → ℝ)
  have ig : Integrable g volume := (integrable_const 1).indicator ms
  rw [Measure.volume_eq_prod] at ig
  have e : (∫ p, upperExcess f p) = ∫ p, ∫ s : I, g (s,p) := by
    apply integral_congr_ae
    filter_upwards with p
    let A := {i : I | upperTrace f i ≤ p.1}
    let B := {i : I | upperTrace (flipOuter f) i ≤ p.2}
    have ma : MeasurableSet A := measurableSet_le ml.measurable measurable_const
    have mb : MeasurableSet B := measurableSet_le mr.measurable measurable_const
    have a : IsLowerSet A := fun _ _ h e => (ml h).trans e
    have b : IsLowerSet B := fun _ _ h e => (mr h).trans e
    change max (volume.real A + volume.real B - 1) 0 =
      ∫ s, (A ∩ σ ⁻¹' B).indicator (1:I → ℝ) s
    rw [integral_indicator_one (ma.inter (mb.preimage unitInterval.measurable_symm)),
      lower_overlap a b mb]
  rw [e,← integral_integral_swap (f:=fun s p => g (s,p)) ig]
  apply integral_congr_ae
  filter_upwards with s
  change (∫ p, (Ici (upperTrace f s) ×ˢ Ici (upperTrace (flipOuter f) (σ s))).indicator
    (1:I × I → ℝ) p) = _
  rw [integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici),Tree.vprod,
    measureReal_def,measureReal_def,unitInterval.volume_Ici,unitInterval.volume_Ici,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace f s).2.2),
    ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace (flipOuter f) (σ s)).2.2)]

theorem top_law (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f) :
    mean (flipTies f)-2*agreement volume f =
      ∫ s, (1-(upperTrace f s:ℝ))*(1-(upperTrace (flipOuter f) (σ s):ℝ)) :=
  (top_excess hf ha h).trans (top_inverse_integral ha)

#print axioms top_law
end Colouring.Continuum
