module

public import SharpProjectionEdges
public import SharpProjectionInverse

@[expose] public section


/-! P04–P06. Trace consequences of the four projection inequalities,
including the exact first constant interval when one actual
projection is wider than its opposite bottom cut. -/

open MeasureTheory Set Filter
open scoped unitInterval

noncomputable section
namespace Colouring.Continuum

variable {f : Rule}

lemma regular_between {x y : ℝ} (hx : 0 ≤ x) (h : x < y) (hy : y ≤ 1) {P : I → Prop}
    (hp : ∀ᵐ i, P i) : ∃ i : I, x < (i:ℝ) ∧ (i:ℝ) < y ∧ P i := by
  let a : I := ⟨x,hx,h.le.trans hy⟩
  let b : I := ⟨y,hx.trans h.le,hy⟩
  have he : volume (Ioo a b) ≠ 0 := by
    rw [unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr h)).ne'
  obtain ⟨i,hi,hu⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae he (ae_restrict_of_ae hp)
  exact ⟨i,hi.1,hi.2,hu⟩

lemma plateau_ne_one (ha : Alternating f) (hp : volume {p | threshold f p = 1} ≠ 0) :
    plateauCut f < 1 := by
  by_contra! h
  have e : ∀ᵐ p : I × I, threshold f p ≠ 1 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
        (volume.ae_ne (1:I)),(Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
        (volume.ae_ne (1:I))] with p hx hy
    have hu : p.1 < 1 := lt_of_le_of_ne p.1.2.2 hx
    exact (plateau_before_cut ha ((show (p.1:ℝ) < 1 from hu).trans_le h) p.2
      (lt_of_le_of_ne p.2.2.2 hy)).ne
  rw [ae_iff] at e
  exact hp (by simpa using e)

theorem no_projection_gap (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hu : (lowerCut f:ℝ) < 1 - plateauCut (flipOuter f)) :
    upperCut f = plateauCut f := by
  refine le_antisymm (upper_le_plateau f) (le_of_not_gt fun h' => ?_)
  obtain ⟨x,hx,hx',hi,hj⟩ := regular_between (upperCut_box f).1 h' (plateauCut_box f).2
    ((plateau_inverse hf ha h).and (inv_projection_outer hf ha h))
  have hl := hj (upper_after_cut ha hx)
  rw [hi (plateau_before_cut ha hx')] at hl
  have hm : (lowerTrace f x:ℝ) ≤ lowerCut f :=
    lower_le_cut (hx'.trans_le (plateauCut_box f).2)
  exact hu.not_ge (hl.trans hm)

lemma trace_lower_plateau (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {x : I} (hx : lowerCut f < x) :
    plateauCut f ≤ (upperTrace f x:ℝ) := by
  by_contra! h'
  obtain ⟨y,hy,hy',hi⟩ := regular_between (upperTrace f x).2.1 h' (plateauCut_box f).2
    (plateau_inverse hf ha h)
  have he := le_inverseTrace ha (z:=x) (x:=y) hy.le
  rw [hi (plateau_before_cut ha hy')] at he
  exact hx.not_ge (le_trans (show x ≤ lowerTrace f y from he)
    (lower_le_cut (hy'.trans_le (plateauCut_box f).2)))

lemma trace_upper_plateau (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hL : upperCut f < 1) (hM : upperCut (flipOuter f) < 1)
    {x : I} (hx : (x:ℝ) < 1 - upperCut (flipOuter f)) :
    (upperTrace f x:ℝ) ≤ plateauCut f := by
  by_contra! h'
  obtain ⟨y,hy,hy',hi⟩ := regular_between (plateauCut_box f).1 h' (upperTrace f x).2.2
    (inv_projection hf ha h hL hM)
  obtain ⟨z,hz,he⟩ := plateau_after_cut ha hy
  have hn : ¬noPlateau f y := fun hh => (hh z hz).ne he
  exact hy'.not_ge (le_of_lt_inverseTrace ha (hx.trans_le (hi.2 hn)))

theorem projection_band (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    (hL : upperCut f < 1) (hM : upperCut (flipOuter f) < 1)
    (hu : (lowerCut f:ℝ) < 1 - plateauCut (flipOuter f)) :
    upperCut f = plateauCut f ∧
    ∀ x : I, lowerCut f < x → (x:ℝ) < 1 - upperCut (flipOuter f) →
      (upperTrace f x:ℝ) = upperCut f := by
  have e := no_projection_gap hf ha h hu
  refine ⟨e,fun x hx hy => ?_⟩
  rw [e]
  exact le_antisymm (trace_upper_plateau hf ha h hL hM hy) (trace_lower_plateau hf ha h hx)

#print axioms projection_band
end Colouring.Continuum
