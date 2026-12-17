module

public import TreeSpikePin

@[expose] public section


/-! A06. Maximize the outgoing response on the whole interval at a
fixed incoming threshold. Contributions below the longer cut pay the
whole low row cost; above the trace they give the usual spectator term. -/

open Set MeasureTheory Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Hessian
open ZPlateau

variable {f g : Rule} {e X s m x y r : I}

def spikePay (g : Rule) (x y z : I) := max ((upperTrace (flipOuter g) x:ℝ)-D g y z) 0

lemma spike_bd (hf : Measurable g) (x y : I) : Integrable (spikePay g x y) volume :=
  ((integrable_const _).sub (((D_bd hf).comp
    (show Measurable (fun z : I => (y,z)) by fun_prop)).int)).sup (integrable_const _)

theorem ordered_spike (a : Selected g) : ∀ᵐ p : P,
    1-(upperTrace (flipOuter g) p.1:ℝ)+(∫ z, spikePay g p.1 p.2 z) ≤ K g p.1 p.2 := by
  let v := upperTrace (flipOuter g)
  let S := fun p : P => {z | D g p.2 z < (v p.1:ℝ)}
  have ho : Optimal (2-2*(1:ℝ)) g := by
    norm_num
    exact fun u hu => a.min.1 u hu.nullMeasurable
  have hm := (upperTrace_mono (flipOuter_alt a.alt)).measurable
  have ht := ordered_response a.meas ho (fun p => Ioi (v p.1)) S
    (measurableSet_lt (α := I) (hm.comp measurable_fst.fst) measurable_snd)
    (measurableSet_lt ((D_bd a.meas).meas.comp (show Measurable
      (fun p : P × I => (p.1.2,p.2)) by fun_prop))
      (hm.subtype_val.comp measurable_fst.fst))
  filter_upwards [ht] with p hp
  have h₁ : (∫ z in Ioi (v p.1), Tree.incoming (event g) (z,p.1)) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun z hz => after_zero_above (flipOuter_alt a.alt) hz 0)
  have h₂ : (∫ z, spikePay g p.1 p.2 z) = volume.real (S p)*(v p.1:ℝ)-
      (∫ z in S p, Tree.outgoing (event g) (p.2,z)) := by
    have hh := (D_bd a.meas).comp (show Measurable (fun z : I => (p.2,z)) by fun_prop)
    have hs : MeasurableSet (S p) := measurableSet_lt hh.meas measurable_const
    have he : (∫ z in S p, (v p.1:ℝ)-D g p.2 z) = volume.real (S p)*(v p.1:ℝ)-
        (∫ z in S p, Tree.outgoing (event g) (p.2,z)) := by
      rw [integral_sub (integrable_const _) hh.int.integrableOn,setIntegral_const,smul_eq_mul]
      rfl
    rw [← he,← integral_indicator hs]
    apply integral_congr_ae
    filter_upwards with z
    by_cases h : z ∈ S p
    · rw [indicator_of_mem h,spikePay,max_eq_left (sub_nonneg.mpr (le_of_lt h))]
    rw [indicator_of_notMem h,spikePay,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  have h₀ : volume.real (Ioi (v p.1)) = 1-(v p.1:ℝ) := by
    rw [measureReal_def,unitInterval.volume_Ioi,ENNReal.toReal_ofReal (sub_nonneg.mpr (v p.1).2.2)]
  rw [h₁,h₀,one_mul,one_mul] at hp
  change _ ≤ N g p.1 p.2 + D g p.1 p.2 - N g p.1 p.2 * D g p.1 p.2 -
    charge (flipOuter g) p.2 p.1 - charge g p.1 p.2 at hp
  rw [h₂,K]
  unfold v at *
  linarith only [hp]

lemma spike_integral (hf : Measurable g) (ha : Alternating g) (hy : 0 < y)
    (h : ∀ᵐ z, z < lowerCut g → 1 < (upperTrace (flipOuter g) x:ℝ)+upperTrace g z →
      D g y z ≤ 1-(upperTrace g z:ℝ)) :
    rowCost g x + (1-(upperTrace g y:ℝ))*(upperTrace (flipOuter g) x:ℝ) ≤
      ∫ z, spikePay g x y z := by
  let v := (upperTrace (flipOuter g) x:ℝ)
  let R := fun z => max (v+(upperTrace g z:ℝ)-1) 0
  have hR : Integrable R volume := ((cost_bounded ha).comp
    (show Measurable (fun z : I => (x,z)) by fun_prop)).int
  have he : (∫ _ in Ioi (upperTrace g y), v) = (1-(upperTrace g y:ℝ))*v := by
    rw [setIntegral_const,smul_eq_mul,measureReal_def,unitInterval.volume_Ioi,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (upperTrace g y).2.2)]
  change (∫ z in Iio (lowerCut g), R z) + (1-(upperTrace g y:ℝ))*v ≤ _
  rw [← he,← integral_indicator measurableSet_Iio,← integral_indicator measurableSet_Ioi,
    ← integral_add (hR.indicator measurableSet_Iio) ((integrable_const v).indicator measurableSet_Ioi)]
  refine integral_mono_ae ((hR.indicator measurableSet_Iio).add
    ((integrable_const v).indicator measurableSet_Ioi)) (spike_bd hf x y) ?_
  filter_upwards [h] with z hz
  by_cases l : z < lowerCut g
  · have hn := l.trans_le (lowerCut_le_upperTrace g hy)
    rw [indicator_of_mem (show z ∈ Iio (lowerCut g) from l),
      indicator_of_notMem (show z ∉ Ioi (upperTrace g y) from hn.not_gt),add_zero]
    by_cases hp : 1 < v+(upperTrace g z:ℝ)
    · unfold R v spikePay
      exact max_le_max (by linarith only [hz l hp]) le_rfl
    rw [show R z = 0 from max_eq_right (sub_nonpos.mpr (le_of_not_gt hp))]
    exact le_max_right _ _
  rw [indicator_of_notMem (show z ∉ Iio (lowerCut g) from l),zero_add]
  by_cases hl : upperTrace g y < z
  · have hd : D g y z = 0 := after_zero_above ha hl 0
    rw [indicator_of_mem (show z ∈ Ioi (upperTrace g y) from hl),spikePay,hd,sub_zero]
    exact le_max_left _ _
  rw [indicator_of_notMem (show z ∉ Ioi (upperTrace g y) from hl)]
  exact le_max_right _ _

theorem spike_F (a : Endpoint f g e X s m)
    (hr : r < lowerCut (flipOuter g)) (h : SpikeExclusion g r) :
    ∀ᵐ p : P, p.1 < r → p.2 < r →
      1-(upperTrace (flipOuter g) p.1:ℝ)*(upperTrace g p.2:ℝ)+rowCost g p.1 ≤ F₂ g p.1 p.2 := by
  let c := a.term.sel
  filter_upwards [ordered_spike c,Z_nonneg c.meas c.min,
    measurePreserving_fst.quasiMeasurePreserving.ae (low_outer a.flat),
    measurePreserving_fst.quasiMeasurePreserving.ae a.spike_test,
    measurePreserving_snd.quasiMeasurePreserving.ae (a.spike_pin hr h),
    measurePreserving_snd.quasiMeasurePreserving.ae (volume.ae_ne (0:I))]
    with p hp hz ho ht hi hn l u
  have he := spike_integral (x:=p.1) c.meas c.alt
    (y:=p.2) (lt_of_le_of_ne p.2.2.1 hn.symm) (by
      filter_upwards [ht (l.trans hr),hi u] with z ht' hi' hq hh
      obtain ⟨hl,hh'⟩ := ht' hq hh
      exact hi' hl hq hh')
  rw [F₂,ho (l.trans hr) _ ((u.trans hr).trans_le c.orient)]
  linarith only [hp,hz,he]

#print axioms spike_F
end Colouring.Continuum.Hessian
