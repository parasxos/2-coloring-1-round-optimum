module

public import TreeTopHinge

@[expose] public section


/-! C06. A product layer formula for two monotone inverse traces.
The two possible interval conventions give the same measure even at
a jump or a plateau. -/

open MeasureTheory Set
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

def reflectAbove (s x : I) : I :=
  ⟨min 1 (1+(s:ℝ)-x),le_min zero_le_one
    (sub_nonneg.mpr (x.2.2.trans (le_add_of_nonneg_right s.2.1))),min_le_left _ _⟩

theorem reflectAbove_meas (s : I) : Measurable (reflectAbove s) := by
  unfold reflectAbove
  fun_prop

theorem reflectAbove_val {s x : I} (hx : s ≤ x) :
    (reflectAbove s x:ℝ) = 1+(s:ℝ)-x := by
  exact min_eq_right (by linarith [show (s:ℝ) ≤ x from hx])

variable {f : Rule}

theorem le_inverseTrace (ha : Alternating f) {z x : I}
    (h : upperTrace f z ≤ x) : (z:ℝ) ≤ inverseTrace f x := by
  have he := measureReal_mono (μ := volume)
    (show Iic z ⊆ {w | upperTrace f w ≤ x} from fun _ hw => (upperTrace_mono ha hw).trans h)
  rw [measureReal_def volume (Iic z),unitInterval.volume_Iic,ENNReal.toReal_ofReal z.2.1] at he
  exact he

theorem le_of_lt_inverseTrace (ha : Alternating f) {z x : I}
    (h : (z:ℝ) < inverseTrace f x) : upperTrace f z ≤ x := by
  by_contra! h'
  have he := measureReal_mono (μ := volume)
    (show {w | upperTrace f w ≤ x} ⊆ Iic z from fun _ hw =>
      le_of_not_gt fun hz => h'.not_ge ((upperTrace_mono ha hz.le).trans hw))
  rw [measureReal_def volume (Iic z),unitInterval.volume_Iic,ENNReal.toReal_ofReal z.2.1] at he
  exact h.not_ge he

private def layer (f : Rule) (s : I) : Set ((I × I) × I) :=
  {p | s < p.2 ∧ upperTrace f p.2 ≤ p.1.1 ∧ upperTrace (flipOuter f) (reflectAbove s p.2) ≤ p.1.2}

private theorem layer_meas (ha : Alternating f) (s : I) : MeasurableSet (layer f s) :=
  (measurableSet_Ioi.preimage measurable_snd).inter
    ((measurableSet_le (α := I) ((upperTrace_mono ha).measurable.comp measurable_snd) measurable_fst.fst).inter
      (measurableSet_le (α := I) (((upperTrace_mono (flipOuter_alt ha)).measurable.comp
        (reflectAbove_meas s)).comp measurable_snd) measurable_fst.snd))

private theorem layer_length (ha : Alternating f) (s x y : I) :
    volume.real {z : I | ((x,y),z) ∈ layer f s} =
      max (inverseTrace f x + inverseTrace (flipOuter f) y - 1 - s) 0 := by
  let a := inverseTrace f x
  let b := inverseTrace (flipOuter f) y
  let W := Subtype.val '' {z : I | ((x,y),z) ∈ layer f s}
  have hw : Ioo (1+(s:ℝ)-b) a ⊆ W := by
    intro w hw
    have hh : w < a := hw.2
    have hl : 1+(s:ℝ)-b < w := hw.1
    have hs : (s:ℝ) < w := by linarith only [hl,show b ≤ 1 from measureReal_le_one]
    let z : I := ⟨w, s.2.1.trans hs.le, hh.le.trans (show a ≤ 1 from measureReal_le_one)⟩
    refine ⟨z,⟨hs,le_of_lt_inverseTrace ha hh,le_of_lt_inverseTrace (flipOuter_alt ha) ?_⟩,rfl⟩
    rw [reflectAbove_val (show s ≤ z from hs.le)]
    change 1 + (s:ℝ) - w < b
    linarith
  have hw' : W ⊆ Icc (1+(s:ℝ)-b) a := by
    rintro _ ⟨z,⟨hz,hx,hy⟩,rfl⟩
    refine ⟨?_,le_inverseTrace ha hx⟩
    have he : (reflectAbove s z:ℝ) ≤ b := le_inverseTrace (flipOuter_alt ha) hy
    rw [reflectAbove_val (show s ≤ z from le_of_lt hz)] at he
    linarith
  have he : volume W = ENNReal.ofReal (a+b-1-s) := by
    have hi := measure_mono (μ := volume) hw
    have hj := measure_mono (μ := volume) hw'
    rw [Real.volume_Ioo] at hi
    rw [Real.volume_Icc] at hj
    rw [show a+b-1-s = a-(1+(s:ℝ)-b) by ring]
    exact le_antisymm hj hi
  rw [measureReal_def,unitInterval.volume_apply,he,ENNReal.toReal_ofReal']

theorem top_layer (ha : Alternating f) (s : I) :
    (∫ x, ∫ y, max (inverseTrace f x + inverseTrace (flipOuter f) y - 1 - s) 0) =
      ∫ x in Ioi s, tailWidth f x * tailWidth (flipOuter f) (reflectAbove s x) := by
  let F := (layer f s).indicator (1 : (I × I) × I → ℝ)
  have hm := layer_meas ha s
  have hi : Integrable F ((volume : Measure (I × I)).prod volume) :=
    (integrable_const _).indicator hm
  have hleft (p : I × I) :
      (∫ z, F (p,z)) = max (inverseTrace f p.1 + inverseTrace (flipOuter f) p.2 - 1 - s) 0 := by
    have hh : MeasurableSet {z : I | (p,z) ∈ layer f s} :=
      hm.preimage (measurable_const.prodMk measurable_id)
    exact (integral_indicator_one hh).trans (layer_length ha s p.1 p.2)
  have hright (z : I) :
      (∫ p : I × I, F (p,z)) =
        (Ioi s).indicator (fun z => tailWidth f z * tailWidth (flipOuter f) (reflectAbove s z)) z := by
    have hh : MeasurableSet {p : I × I | (p,z) ∈ layer f s} :=
      hm.preimage (measurable_id.prodMk measurable_const)
    have h' : (∫ p : I × I, F (p,z)) = volume.real {p : I × I | (p,z) ∈ layer f s} :=
      integral_indicator_one hh
    rw [h']
    by_cases hz : s < z
    · have eq : {p : I × I | (p,z) ∈ layer f s} =
          Ici (upperTrace f z) ×ˢ Ici (upperTrace (flipOuter f) (reflectAbove s z)) := by
        ext p
        exact and_iff_right hz
      have hv (a : I) : volume.real (Ici a) = 1 - (a:ℝ) := by
        rw [measureReal_def,unitInterval.volume_Ici,ENNReal.toReal_ofReal (sub_nonneg.mpr a.2.2)]
      rw [indicator_of_mem (show z ∈ Ioi s from hz),eq,Tree.vprod,hv,hv]
      rfl
    · rw [indicator_of_notMem (show z ∉ Ioi s from hz)]
      simp [layer,hz]
  have he := (integral_prod _ hi).symm.trans (integral_prod_symm _ hi)
  have hx : Integrable (fun p : I × I => ∫ z, F (p,z)) ((volume : Measure I).prod volume) :=
    hi.integral_prod_left
  simp_rw [hright] at he
  rw [Measure.volume_eq_prod (α := I) (β := I), integral_prod _ hx] at he
  simp_rw [hleft] at he
  rwa [← integral_indicator measurableSet_Ioi]

#print axioms top_layer
end Colouring.Continuum
