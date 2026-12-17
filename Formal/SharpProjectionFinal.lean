module

public import SharpProjectionCharge

@[expose] public section


/-! P03–P08. The positive unequal orientation suffices for the
geometric and quantitative projection conclusions. The upper endpoint
is taken from a closed sublevel and the lower endpoint from a strict
one, retaining both sides of any jump. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau

variable {f : Rule}

lemma width_terminal_mass (h : Selected f) (hv : bCut f < q f) :
    (q f-bCut f)*area f/q f ≤ ∫ i in Ioo (bRank f) (lowerCut f), width f i := by
  let c := (upperTrace f (bRank f):ℝ)-q f
  have he : bRank f < lowerCut f := hv
  have hl : (∫ i in Iio (bRank f), width f i) ≤ ∫ _ in Iio (bRank f), c := by
    refine setIntegral_mono_on_ae (width_int h.meas h.alt).integrableOn (integrable_const _)
      measurableSet_Iio ?_
    filter_upwards [width_trace h.meas h.alt h.min] with i hi
    intro hh
    rw [hi (lt_trans hh he)]
    exact sub_le_sub (show (upperTrace f i:ℝ) ≤ upperTrace f (bRank f) from
      upperTrace_mono h.alt (le_of_lt hh)) le_rfl
  have hr : (∫ _ in Ioo (bRank f) (lowerCut f), c) ≤
      ∫ i in Ioo (bRank f) (lowerCut f), width f i := by
    refine setIntegral_mono_on_ae (integrable_const _) (width_int h.meas h.alt).integrableOn
      measurableSet_Ioo ?_
    filter_upwards [width_trace h.meas h.alt h.min] with i hi
    intro hh
    rw [hi hh.2]
    exact sub_le_sub (show (upperTrace f (bRank f):ℝ) ≤ upperTrace f i from
      upperTrace_mono h.alt hh.1.le) le_rfl
  rw [setIntegral_const,smul_eq_mul,massIio] at hl
  rw [setIntegral_const,smul_eq_mul,massIoo he.le] at hr
  change _ ≤ bCut f*c at hl
  change (q f-bCut f)*c ≤ _ at hr
  rw [div_le_iff₀ (qpos h),area,initial_split (width_int h.meas h.alt) he.le]
  linarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hv.le),
    mul_le_mul_of_nonneg_left hr (bCut_box f).1]

theorem Selected.projections_of_orientation (h : Selected f)
    (hn : volume {p | threshold f p = 1} ≠ 0) (hd : t f < q f)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    ∃ e X : I, PositiveProjection f e X := by
  let r := σ (edgeInv f)
  let X := ⨆ y : I, ⨆ _ : y < r, upperTrace f y
  have ho := projection_overflow h hn hu hv
  have hh := projection_sum h hn hu hv
  obtain ⟨hl,hr⟩ := edge_range h hn hu hv
  have hc := (projection_area h hn hu hv).2
  refine ⟨r,X,hd,hn,⟨hu,hv⟩,projection_endpoints h hn hu hv,
    ⟨fun _ hx => no_overflow_trace h.alt ho hx,project_no_v h hn hu hv⟩,hr,hl,
    ?_,?_,?_,?_,fun _ hy => dual_edge h hn hu hv hy,sharp_edge h hn hu hv,hc,
    projection_j h ho,?_,?_⟩
  · intro y hy hy'
    unfold r at hy'
    rw [unitInterval.symm_symm] at hy'
    exact edge_band h hn hu hv hy hy'
  · intro y hy
    change 1-(1-(edgeInv f:ℝ)) ≤ _
    rw [sub_sub_cancel]
    exact inverseTrace_mono (flipOuter f) (show upperRank (flipOuter f) ≤ y from hy.le)
  · exact fun y hy => le_iSup_of_le y (le_iSup_of_le hy le_rfl)
  · intro x hx
    obtain ⟨y,hy⟩ := lt_iSup_iff.mp hx
    obtain ⟨hy',he⟩ := lt_iSup_iff.mp hy
    exact ⟨y,hy',he⟩
  · have hc' : area f/u f < q f-bCut f := (div_lt_iff₀ (upos h)).mpr hc
    exact hh.trans (sub_le_self _ (mul_nonneg (sub_nonneg.mpr hc'.le)
      (area_nonneg (flipOuter_meas h.meas) (flipOuter_alt h.alt)
        (flipOuter_minimal h.meas h.min))))
  · have he := mul_le_mul_of_nonneg_left (width_terminal_mass h hv)
      (add_nonneg (tpos h).le (bCut_box f).1)
    rw [← mul_div_assoc,← mul_assoc] at he
    linarith only [he,hh]

#print axioms Selected.projections_of_orientation
end Colouring.Continuum
