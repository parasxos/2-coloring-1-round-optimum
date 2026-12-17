module

public import SharpEdgeRank

@[expose] public section


/-! P08. Direct integration on the two original curves. The omitted
part on the initial interval is charged via shortArea, so the
calculation does not need a separate bound on the dual overlap. -/

open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum

open ZPlateau Intermediate

variable {f : Rule}

lemma projection_low_tail (h : Selected f) (hn : volume {p | threshold f p = 1} ≠ 0)
    (hu : t f < aCut f) (hv : bCut f < q f) :
    right (flipOuter f) ≤ bCut f*(u f*(q f-bCut f) -
      (∫ x in Ioo (bRank f) (lowerCut f), width f x)) := by
  have he : bRank f < lowerCut f := hv
  have h₀ : (∫ x in Ioo 0 (bRank f), curveProduct f x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hu : upperCut (flipOuter f) < (σ x:ℝ) :=
      lt_sub_comm.mp (show (x:ℝ) < 1-upperCut (flipOuter f) from hx.2)
    have hb : b f x = 0 := by
      unfold b tailWidth
      rw [upper_after_cut (flipOuter_alt h.alt) hu]
      exact sub_self _
    rw [curve,inverse_zero (hx.2.trans he),hb,sub_self,zero_mul]
  rw [← left_eq h.alt,split_interval (curve_int h.alt) (show (0:I) ≤ bRank f from (bRank f).2.1)
    he.le,h₀,zero_add]
  have h₁ : (∫ x in Ioo (bRank f) (lowerCut f), curveProduct f x) ≤
      ∫ x in Ioo (bRank f) (lowerCut f), bCut f*(u f-width f x) := by
    refine setIntegral_mono_on_ae (curve_int h.alt).integrableOn
      (((integrable_const _).sub (width_int h.meas h.alt)).const_mul _).integrableOn
      measurableSet_Ioo ?_
    filter_upwards [width_trace h.meas h.alt h.min] with x hx
    intro hi
    have hx' : lowerCut (flipOuter f) < σ x := by
      change t f < 1-(x:ℝ)
      have hh : (x:ℝ) < q f := hi.2
      have hh' := upos h
      unfold u at hh'
      linarith only [hh,hh']
    have hv' : b f x ≤ bCut f := projection_tail (flipOuter_meas h.meas)
      (flipOuter_alt h.alt) (flipOuter_minimal h.meas h.min) (flip_plateau_pos hn)
      ((min_le_left _ _).trans_lt hx')
    have hB : t f ≤ ZPlateau.B f x := by
      have hs : Iio (lowerCut (flipOuter f)) ⊆ {y | upperTrace (flipOuter f) y ≤ σ x} := by
        intro y hy
        exact (project_no_v h hn hu hv y hy).trans (sub_le_sub_left (show (x:ℝ) ≤ q f from hi.2.le) 1)
      exact (massIio (lowerCut (flipOuter f))).symm.trans_le (measureReal_mono hs)
    have hA : t f ≤ a f x := le_sub_comm.mp (no_overflow_trace h.alt
      (projection_overflow h hn hu hv) hi.2)
    have hl : u f - width f x = a f x - t f := by
      rw [hx hi.2]
      unfold u a tailWidth
      ring
    rw [curve,inverse_zero hi.2,hl]
    linarith only [mul_le_mul_of_nonneg_left hB (b_box f x).1,
      mul_le_mul_of_nonneg_right hv' (sub_nonneg.mpr hA)]
  rw [integral_const_mul,integral_sub (integrable_const _) (width_int h.meas h.alt).integrableOn,
    setIntegral_const,smul_eq_mul,massIoo he.le,mul_comm (_ - _) (u f)] at h₁
  exact h₁

lemma projection_left_mass (h : Selected f) (hv : bCut f < q f) :
    (∫ i in core f, max (bCut f-A f i) 0) ≤ ∫ i in Iio (bRank f), width f i := by
  let g := fun i => max (bCut f-A f i) 0
  have im : Integrable g volume :=
    ((integrable_const _).sub (inverse_integrable f)).sup (integrable_const _)
  let k := (Iio (lowerCut f)).indicator (fun _ => bCut f)
  have ik : Integrable k volume := (integrable_const _).indicator measurableSet_Iio
  have hm : (∫ i in core f, g i) + (∫ i, k i) ≤ ∫ i, g i := by
    rw [← integral_indicator (show MeasurableSet (core f) from measurableSet_Ioo),
      ← integral_add (im.indicator (show MeasurableSet (core f) from measurableSet_Ioo)) ik]
    refine integral_mono ((im.indicator (show MeasurableSet (core f) from measurableSet_Ioo)).add ik) im ?_
    intro i
    dsimp only
    unfold k
    by_cases h₀ : i < lowerCut f
    · rw [indicator_of_mem (show i ∈ Iio (lowerCut f) from h₀),
        indicator_of_notMem (show i ∉ core f from fun e => h₀.not_gt e.1)]
      unfold g
      rw [inverse_zero h₀,sub_zero,max_eq_left (bCut_box f).1,zero_add]
    rw [indicator_of_notMem (show i ∉ Iio (lowerCut f) from h₀),add_zero]
    by_cases h' : i ∈ core f
    · rw [indicator_of_mem h']
    rw [indicator_of_notMem h']
    exact le_max_right _ _
  have hg : (∫ i, g i) = bCut f - shortArea f (bRank f) := by
    let j := fun i => min (bCut f) (inverseTrace f i)
    have ij : Integrable j volume := (integrable_const _).inf (inverse_integrable _)
    have hz : g = fun i => bCut f - j i := by
      funext i
      unfold g j A
      rcases le_total (bCut f) (inverseTrace f i) with h'|h'
      · rw [min_eq_left h',max_eq_right (sub_nonpos.mpr h'),sub_self]
      rw [min_eq_right h',max_eq_left (sub_nonneg.mpr h')]
    rw [hz,integral_sub (integrable_const _) ij,integral_const,probReal_univ,one_smul]
    rfl
  have hj : shortArea f (bRank f) =
      (bCut f)*(1-q f) - ∫ i in Iio (bRank f), width f i := by
    rw [shortArea_eq h.alt]
    have he : (∫ z in Iio (bRank f), 1-(upperTrace f z:ℝ)) =
        ∫ z in Iio (bRank f), (1-q f) - width f z := by
      apply setIntegral_congr_ae measurableSet_Iio
      filter_upwards [width_trace h.meas h.alt h.min] with z hz
      intro hi
      rw [hz (lt_trans hi (show bRank f < lowerCut f from hv))]
      ring
    rw [he,integral_sub (integrable_const _) (width_int h.meas h.alt).integrableOn,
      setIntegral_const,smul_eq_mul,massIio]
    rfl
  unfold k at hm
  rw [integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,massIio,hg,hj] at hm
  change (∫ i in core f, g i) + q f*bCut f ≤ _ at hm
  change (∫ i in core f, g i) ≤ _
  linarith only [hm]

#print axioms projection_low_tail
#print axioms projection_left_mass
end Colouring.Continuum
