module

public import SharpKernelLow
public import Initial

@[expose] public section


/-! Initial endpoint and arbitrary low rank. For the discriminant
only the upper bound on this mixed contraction is needed. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian

open ZPlateau
open Collapse (Bounded bbits)
variable {f : Rule} {s : I}

lemma initial_deg (a : FlatLow f s)
    (h : ∀ᵐ p:T, p.2.2 < s → (f p = true ↔ p.2.1 < lowerTrace (flipOuter f) p.1)) :
    ∀ᵐ p : P, p.1 < lowerCut (flipOuter f) → p.2 < s →
      N f p.1 p.2 = 1-(upperTrace (flipOuter f) p.1:ℝ) := by
  have he := Measure.measurePreserving_swap.quasiMeasurePreserving.ae h
  rw [Measure.volume_eq_prod] at he
  filter_upwards [Measure.ae_ae_of_ae_prod he,measurePreserving_fst.quasiMeasurePreserving.ae
    (bottom_inverse a.flip.meas a.flip.alt a.flip.opt)] with p hp hi
  intro l r
  have he₀ : {z | f (z,p.1,p.2) = true} =ᵐ[volume] {z | lowerTrace (flipOuter f) z ≤ p.1}ᶜ := by
    filter_upwards [hp] with z hz
    exact (hz r).trans not_le.symm
  have hm := measurableSet_le (lowerTrace_mono a.flip.alt).measurable (measurable_const (a:=p.1))
  change volume.real {z | f (z,p.1,p.2) = true} = _
  rw [measureReal_congr he₀,measureReal_compl hm,probReal_univ,
    (hi (trace_below_cut a.flip.meas a.flip.alt a.flip.opt l)).2]

private lemma nonneg_charge (f : Rule) (x y : I) : 0 ≤ charge f x y := by
  apply integral_nonneg
  intro z
  exact mul_nonneg (bits_bounds f _).1 (outDeg f _).2.1

theorem initial_K (a : FlatLow f s)
    (x y : I) (hy : 0 < y) (hn : N f x y = 1-(upperTrace (flipOuter f) x:ℝ)) :
    K f x y ≤ 1 - q f*(upperTrace (flipOuter f) x:ℝ) +
      (∫ z in Iio (lowerCut f), max ((upperTrace (flipOuter f) x:ℝ)+(upperTrace f z:ℝ)-1) 0) := by
  let v := (upperTrace (flipOuter f) x:ℝ)
  let A := fun z => max (v+(upperTrace f z:ℝ)-1) 0
  let w := fun z => W f x y z
  let d := fun z => D f y z
  have iw : Bounded w := (bbits a.meas).comp (v:=fun z => (x,y,z)) (by fun_prop)
  have id' : Bounded d := (D_bd a.meas).comp (v:=fun z => (y,z)) (by fun_prop)
  have ia : Integrable A volume := (((integrable_const v).add
    (int_unit (upperTrace_mono a.alt).measurable.subtype_val
      (fun z => (upperTrace f z).2))).sub (integrable_const _)).sup (integrable_const _)
  have hp : (∫ z, w z*v-w z*d z) ≤ ∫ z,
      (Iio (lowerCut f)).indicator A z + (Ioi (lowerCut f)).indicator (fun _ => v) z := by
    refine integral_mono_ae ((iw.int.mul_const _).sub (iw.mul id').int)
      ((ia.indicator measurableSet_Iio).add ((integrable_const _).indicator measurableSet_Ioi)) ?_
    filter_upwards [spectator a.meas a.alt a.opt,volume.ae_ne (lowerCut f)] with z hz hne
    have hw : w z = 0 ∨ w z = 1 := by
      by_cases h : f (x,y,z) = true
      · exact Or.inr (W_one h)
      exact Or.inl (W_zero h)
    rcases lt_or_gt_of_ne hne with h|h
    · rw [indicator_of_mem (show z ∈ Iio (lowerCut f) from h),indicator_of_notMem
        (show z ∉ Ioi (lowerCut f) from h.not_gt),add_zero]
      have hd : 1-(upperTrace f z:ℝ) ≤ d z := (hz h y hy).2
      rcases hw with he|he
      · rw [he,zero_mul,zero_mul,sub_zero]
        exact le_max_right _ _
      rw [he,one_mul,one_mul]
      exact (show v-d z ≤ v+(upperTrace f z:ℝ)-1 by linarith only [hd]).trans (le_max_left _ _)
    rw [indicator_of_notMem (show z ∉ Iio (lowerCut f) from h.not_gt),
      indicator_of_mem (show z ∈ Ioi (lowerCut f) from h),zero_add]
    rcases hw with he|he
    · rw [he,zero_mul,zero_mul,sub_zero]
      exact (upperTrace (flipOuter f) x).2.1
    rw [he,one_mul,one_mul]
    exact sub_le_self _ (outDeg f _).2.1
  rw [integral_sub (iw.int.mul_const _) (iw.mul id').int,integral_mul_const,
    integral_add (ia.indicator measurableSet_Iio) ((integrable_const _).indicator measurableSet_Ioi),
    integral_indicator measurableSet_Iio,integral_indicator measurableSet_Ioi,
    setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Ioi,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (lowerCut _).2.2)] at hp
  change (∫ z, W f x y z) * v - charge f x y ≤ _ + (1-q f)*v at hp
  rw [D_integral a.meas] at hp
  unfold A v at hp
  unfold K
  rw [hn]
  linarith only [hp,nonneg_charge (flipOuter f) y x]

theorem initial_F (a : FlatLow f s)
    (h : ∀ᵐ p:T, p.2.2 < s → (f p = true ↔ p.2.1 < lowerTrace (flipOuter f) p.1)) :
    ∀ᵐ p : P, p.1 < lowerCut (flipOuter f) → p.2 < s →
      F₂ f p.1 p.2 ≤ 1 - q f*(upperTrace (flipOuter f) p.1:ℝ) +
      (∫ z in Iio (lowerCut f), max ((upperTrace (flipOuter f) p.1:ℝ)+(upperTrace f z:ℝ)-1) 0) := by
  filter_upwards [initial_deg a h,measurePreserving_fst.quasiMeasurePreserving.ae
    (low_outer a),measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hi ho hn
  intro l r
  have hz : Z f p.1 p.2 = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [volume.ae_ne (0:I)] with z hz
    have hh : f (p.1,z,p.2) ≠ true := fun hh =>
      (threshold_pos a.alt (lt_of_le_of_ne z.2.1 hz.symm) hh).ne' (a.flip.low_zero r l)
    rw [W_zero hh,zero_mul]; rfl
  rw [F₂,hz,ho l p.2 (r.trans_le a.leL),add_zero,sub_zero]
  exact initial_K a _ _ (lt_of_le_of_ne p.2.2.1 hn.symm) (hi l r)

#print axioms initial_F
end Colouring.Continuum.Hessian
