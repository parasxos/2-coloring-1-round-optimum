module

public import StrictEqualOverflow

@[expose] public section


/-! E02 and E03. Rigidity at equal cuts conditional only on the
reweighting estimate E01. All constants are for the true optimum. -/
open MeasureTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Colouring.Continuum.Selected
open ZPlateau

variable {f : Rule}

lemma penalty_linear (h : Selected f) (ht : t f = q f) :
    5*penalty f 1 ≤ 4*(t f*area f+q f*area (flipOuter f)) := by
  have he := (h.equal_range ht).2.1
  have hh : (∫ p in lowRect f, 5*penFn f 1 p) ≤ ∫ p in lowRect f, 4*widthSum f p := by
    refine setIntegral_mono_on_ae ((pen_int h.meas h.alt 1).const_mul _).integrableOn
      ((widthSum_int h.meas h.alt).const_mul _).integrableOn (lowRect_meas _) ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := (volume : Measure I))).ae
        (width_range (flipOuter_meas h.meas) (flipOuter_alt h.alt)
          (flipOuter_minimal h.meas h.min)),
      (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure I))).ae
        (width_range h.meas h.alt h.min)] with p hp hq
    intro l
    have mv : width (flipOuter f) p.1 ∈ Icc 0 (1-t f) := hp l.1
    have mr := hq l.2
    rw [pen_value]
    rcases le_total (widthSum f p-u f) 0 with k|k
    · rw [max_eq_right k,mul_zero]
      exact mul_nonneg (by norm_num) (add_nonneg mr.1 mv.1)
    rw [max_eq_left k,widthSum]
    linarith only [mr.2,mv.2,ht,equal_room ht,he]
  rw [integral_const_mul,integral_const_mul,pen_rect h.meas h.alt,widthSum_eq h.meas h.alt] at hh
  exact hh

lemma penalty_quadratic (h : Selected f) (ht : t f = q f) :
    penalty f 1 ≤ 12*q f*(area f + area (flipOuter f))^2 := by
  obtain ⟨hl,_,hu,_⟩ := h.equal_range ht
  have hk : 1/4 ≤ (12*q f)*(u f)^2 := by
    rcases le_total 0.33 (q f) with k|k
    · exact le_trans (show 1/4 ≤ (12*0.33:ℝ)*0.254^2 by norm_num) (by gcongr)
    · have h' : 0.34 ≤ u f := by linarith [equal_room ht]
      exact le_trans (show 1/4 ≤ (12*0.29:ℝ)*0.34^2 by norm_num) (by gcongr)
  apply le_of_mul_le_mul_right _ (pow_pos (upos h) 2)
  linarith only [h.penalty_product,sq_nonneg (area f-area (flipOuter f)),
    mul_le_mul_of_nonneg_right hk (sq_nonneg (area f+area (flipOuter f)))]

theorem equal_areas (h : Selected f) (ht : t f = q f) :
    let A := area f + area (flipOuter f)
    let Δ := (Sharp.base (q f)-j f)/q f
    0 ≤ A ∧ A ≤ 5*Δ ∧ A ≤ Δ + 12*A^2 := by
  have hm := h.area_identity
  have hl := h.penalty_linear ht
  rw [ht,equal_scale ht] at hm
  rw [ht] at hl
  refine ⟨add_nonneg (area_nonneg h.meas h.alt h.min)
    (area_nonneg (flipOuter_meas h.meas) (flipOuter_alt h.alt)
      (flipOuter_minimal h.meas h.min)),?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ (qpos h)]
    linarith only [hm,hl]
  · rw [← sub_le_iff_le_add,le_div_iff₀ (qpos h)]
    linarith only [hm,h.penalty_quadratic ht]

theorem equal_rigidity {k : ℝ} (h : Selected f) (ht : t f = q f)
    (hk : Sharp.BinaryMinimum gamma k)
    (hr : Sharp.binary gamma (1-2*q f)-completedIidOptimum (volume : Measure I) ≤
      (1+(q f/u f)/2+(q f/u f)^2)*(area f+area (flipOuter f))^2) :
    q f = (1-k)/2 ∧ area f = 0 ∧ area (flipOuter f) = 0 ∧ H f = 0 ∧
      completedIidOptimum (volume : Measure I) = Sharp.binary gamma k := by
  obtain ⟨ha,h₁,h₂⟩ := h.equal_areas ht
  have he := h.plateau
  rw [ht,equal_room ht] at he
  rw [equal_room ht] at hr
  obtain ⟨hw,h₀,r⟩ := Sharp.equal_optimum hk he h.identity (h.equal_mass ht) (h.correction ht)
    ha h₁ h₂ hr
  have l := area_nonneg h.meas h.alt h.min
  have u' := area_nonneg (flipOuter_meas h.meas) (flipOuter_alt h.alt)
    (flipOuter_minimal h.meas h.min)
  exact ⟨hw,by linarith,by linarith,r⟩

#print axioms equal_areas
#print axioms equal_rigidity
end Colouring.Continuum.Selected
