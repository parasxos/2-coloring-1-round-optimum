module

public import StrictBottomLaw
public import ZeroMean

@[expose] public section


open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma Minimal.cut_product (h : Minimal 0 f) (hf : Measurable f) (ha : Alternating f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    1-mean f-2*agreement volume f ≤ q*t*(1-q-t) := by
  let q := lowerCut f
  let t := lowerCut (flipOuter f)
  let u := 1-(q:ℝ)-t
  have hj : 0 < 1-mean f-2*agreement volume f := lt_trans (by norm_num) (h.bottom_gain hf)
  have he := cut_sum_lt_one hf ha h hj
  have hu : 0 < u := by unfold u q t; linarith
  let r := Iic t ×ˢ Iic q
  have hr : MeasurableSet r := measurableSet_Iic.prod measurableSet_Iic
  have hs : (∫ p, r.indicator (fun _ => u) p) = (q:ℝ)*t*u := by
    rw [integral_indicator hr,setIntegral_const,smul_eq_mul]
    unfold r
    rw [Tree.vprod,measureReal_def,measureReal_def,unitInterval.volume_Iic,
      unitInterval.volume_Iic,ENNReal.toReal_ofReal t.2.1,ENNReal.toReal_ofReal q.2.1]
    ring
  rw [bottom_excess hf ha h]
  apply le_trans _ hs.le
  apply integral_mono_of_nonneg
  · exact Filter.Eventually.of_forall fun _ => le_max_right _ _
  · exact (integrable_const u).indicator hr
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
      (volume.ae_ne (0:I)), (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
        (volume.ae_ne (0:I))] with p hx hy
  have hl : (q:ℝ) ≤ upperTrace f p.2 := lowerCut_le_upperTrace f
    (lt_of_le_of_ne p.2.2.1 (Ne.symm hy))
  have hr : (t:ℝ) ≤ upperTrace (flipOuter f) p.1 :=
    lowerCut_le_upperTrace _ (lt_of_le_of_ne p.1.2.1 (Ne.symm hx))
  unfold excessBottom
  by_cases hp : p ∈ r
  · rw [indicator_of_mem hp]
    exact max_le (by unfold u; linarith) hu.le
  rw [indicator_of_notMem hp]
  refine max_le ?_ le_rfl
  change ¬ (p.1 ≤ t ∧ p.2 ≤ q) at hp
  rcases not_and_or.mp hp with x|y
  · have hh : 1-(q:ℝ) ≤ upperTrace (flipOuter f) p.1 :=
      exterior_trace (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h) (lt_of_not_ge x)
    linarith
  · have hh : 1-(t:ℝ) ≤ upperTrace f p.2 := exterior_trace hf ha h (lt_of_not_ge y)
    linarith

private lemma all_large {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : x+y+z = 1)
    (hp : 0.01768 < x*y*z) : 0.07072 < x := by
  have hu : y+z ≤ 1 := by linarith
  have h₂ := add_nonneg hy hz
  nlinarith [mul_nonneg hx (show 0 ≤ 1/4-y*z by nlinarith [sq_nonneg (y-z)])]

theorem Minimal.cut_bounds (h : Minimal 0 f) (hf : Measurable f) (ha : Alternating f) :
    let q := (lowerCut f:ℝ)
    let t := (lowerCut (flipOuter f):ℝ)
    0.07072 < q ∧ 0.07072 < t ∧ 0.07072 < 1-q-t := by
  let q := (lowerCut f:ℝ)
  let t := (lowerCut (flipOuter f):ℝ)
  have hq : 0 ≤ q := (lowerCut f).2.1
  have ht : 0 ≤ t := (lowerCut (flipOuter f)).2.1
  have hj := h.bottom_gain hf
  have hu : 0 ≤ 1-q-t := by
    have e := cut_sum_lt_one hf ha h (by linarith)
    unfold q t
    linarith
  have he : 0.01768 < q*t*(1-q-t) := hj.trans_le (h.cut_product hf ha)
  exact ⟨all_large hq ht hu (by ring) he,all_large ht hq hu (by ring) (by linarith),
    all_large hu hq ht (by ring) (by linarith)⟩

end Colouring.Continuum
#print axioms Colouring.Continuum.Minimal.cut_bounds
