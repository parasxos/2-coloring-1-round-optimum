module

public import SharpDualCuts
public import SharpDualStrict
public import SharpProjectionGeometry

@[expose] public section


/-! P06. A positive row of the old rule is also positive after the
tie flip. On the dual this would force a projection gap. Matched
overflow gives the other pointwise bound. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule}

lemma positive_above (hf : Measurable f) (ha : Alternating f) (h : Minimal 0 f)
    {x : I} (hx : 1 - q f < (upperTrace (flipOuter f) x:ℝ)) :
    ∀ x' y : I, x < x' → 0 < y → 0 < threshold (flipTies f) (x',y) := by
  have hr : ∀ᵐ p, f p = true ↔ incident f p < 1 := by
    simpa only [zero_div,sub_zero] using strict_response hf h
  have hw := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
    (weight_bounds hf ha h)
  have hw' := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
    (weight_bounds (flipOuter_meas hf) (flipOuter_alt ha) (flipOuter_minimal hf h))
  have hs := ((low_sign hf ha hr).and (flip_threshold hf ha h)).and (hw.and hw')
  rw [Measure.volume_eq_prod] at hs
  intro x' y hx' hy
  obtain ⟨i,hi,hi',he⟩ := regular_between x.2.1 (show (x:ℝ) < x' from hx') x'.2.2
    (Measure.ae_ae_of_ae_prod hs)
  obtain ⟨j,hj,⟨hs,hg⟩,h₁,h₂⟩ := low_hit hy he
  have hl : q f ≤ (upperTrace f j:ℝ) := lowerCut_le_upperTrace f hj.1
  have hm : (upperTrace (flipOuter f) x:ℝ) ≤ upperTrace (flipOuter f) i :=
    upperTrace_mono (flipOuter_alt ha) hi.le
  have hp : 0 < threshold f (i,j) := by
    apply hs.mpr
    change wL f j + wL (flipOuter f) i < 1
    have hu : wL f j ≤ 1 - (upperTrace f j:ℝ) := h₁.1
    have hv : wL (flipOuter f) i ≤ 1 - (upperTrace (flipOuter f) i:ℝ) := h₂.1
    linarith only [hu,hv,hl,hm,hx]
  have hi₀ : 0 < threshold (flipTies f) (i,j) :=
    (show (0:ℝ) < threshold f (i,j) from hp).trans_le ((le_max_left _ _).trans_eq hg.symm)
  exact hi₀.trans_le (threshold_mono (flip_alt ha)
    (show (i,j) ≤ (x',y) from ⟨hi'.le,hj.2.le⟩))

lemma project_no_v (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    ∀ x : I, x < lowerCut (flipOuter f) → (upperTrace (flipOuter f) x:ℝ) ≤ 1 - q f := by
  obtain ⟨z,hz,hz',hl⟩ := projection_witness h hn hu hv
  have hh := dualSwap_plateau h.meas h.alt h.min hz hz'.le hl
  have hf := flipOuter_meas h.meas
  have ha := flipOuter_alt h.alt
  have hm := flipOuter_minimal h.meas h.min
  let g := flipOuter (dualSwap f)
  have e : (lowerCut g:ℝ) < 1-plateauCut (flipOuter g) := by
    have e₀ : (lowerCut g:ℝ) = 1-upperCut (flipOuter f) := by
      unfold g
      rw [← dualSwap_flip,dualSwap_q hf ha hm]
    rw [e₀]
    exact sub_lt_sub_left hh _
  have he := strict_no_projection_gap (flipOuter_meas (dualSwap_meas h.meas))
    (flipOuter_alt (dualSwap_alt h.alt)) (flipOuter_response (dualSwap_response h.meas h.alt h.min)) e
  have he' : plateauCut g = 1 - t f := by
    rw [← he]
    rw [← dualSwap_flip,dualSwap_L hf ha hm]
    rfl
  intro x hx
  by_contra! h'
  obtain ⟨x',hx',ht⟩ := exists_between hx
  have hr : plateauCut g < (σ x':ℝ) := by
    rw [he']
    exact sub_lt_sub_left (show (x':ℝ) < t f from ht) _
  obtain ⟨y,hy,hy'⟩ := plateau_after_cut (flipOuter_alt (dualSwap_alt h.alt)) hr
  have hc : (threshold (dualSwap f) (y,σ x'):ℝ) = 1 := congrArg Subtype.val hy'
  rw [dualSwap_threshold h.meas,unitInterval.symm_symm] at hc
  have h₀ : (0:I) < σ y := show (0:ℝ) < 1-(y:ℝ) from sub_pos.mpr hy
  have h₁ : (0:ℝ) < threshold (flipTies f) (x',σ y) :=
    positive_above h.meas h.alt h.min h' _ _ hx' h₀
  linarith only [hc,h₁]

lemma projection_overflow (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    overflow f = 0 := by
  rw [h.overflow_control.1]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  exact max_eq_right (sub_nonpos.mpr (project_no_v h hn hu hv x hx))

lemma no_overflow_trace (ha : Alternating f) (ho : overflow f = 0)
    {x : I} (hx : x < lowerCut f) : (upperTrace f x:ℝ) ≤ 1 - t f := by
  let g := fun i : I => max ((upperTrace f i:ℝ)-(1-t f)) 0
  have hi : Integrable g volume :=
    PairStep.price_int (((upperTrace_mono ha).measurable.subtype_val.sub measurable_const).max
      measurable_const) (fun i => ⟨le_max_right _ _,max_le
        ((sub_le_self _ (sub_nonneg.mpr (lowerCut (flipOuter f)).2.2)).trans
          (upperTrace f i).2.2) zero_le_one⟩)
  have he := (integral_eq_zero_iff_of_nonneg (f:=g)
    (fun _ => le_max_right _ _) hi.integrableOn).mp ho
  have hm : volume.restrict (Iio (lowerCut f)) (Ioo x (lowerCut f)) ≠ 0 := by
    rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_self_of_subset_left
      (show Ioo x (lowerCut f) ⊆ Iio (lowerCut f) from fun _ hh => hh.2),unitInterval.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hx)).ne'
  obtain ⟨i,hi',hg⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hm (ae_restrict_of_ae he)
  exact le_trans (show (upperTrace f x:ℝ) ≤ upperTrace f i from upperTrace_mono ha hi'.1.le)
    (sub_nonpos.mp ((le_max_left _ _).trans_eq hg))

#print axioms projection_overflow
#print axioms no_overflow_trace
end Colouring.Continuum
